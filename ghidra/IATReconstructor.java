//IAT Reconstruction for Packed/Themida Memory Dumps
//
// Two modes:
//
//   MODE A -- API Map (for runtime memory dumps with resolved pointers):
//     1. python gen_api_map.py --pid <PID> -o api_map.tsv
//     2. Ghidra: run this script, select api_map.tsv
//
//   MODE B -- Live Fixup (for static PE files with zeroed IAT):
//     1. python resolve_iat_live.py --pid <PID> --module X.dll -o iat_fixup.tsv
//     2. Ghidra: run this script, select iat_fixup.tsv
//
// Auto-detects format from file header comment.
// After reconstruction: run ObservableQuotient.java (Ctrl+Shift+Q)
//
//@author ObfuscationMath
//@category Deobfuscation
//@keybinding ctrl shift I
//@menupath Analysis.IAT Reconstruction

import ghidra.app.script.GhidraScript;
import ghidra.program.model.address.Address;
import ghidra.program.model.address.AddressFactory;
import ghidra.program.model.listing.Function;
import ghidra.program.model.mem.Memory;
import ghidra.program.model.symbol.ExternalManager;
import ghidra.program.model.symbol.SourceType;
import ghidra.program.model.symbol.Symbol;
import ghidra.program.model.symbol.SymbolIterator;
import ghidra.program.model.symbol.SymbolTable;

import java.io.*;
import java.util.*;

public class IATReconstructor extends GhidraScript {

    // Counters
    private int resolvedNew = 0;
    private int alreadyLabeled = 0;

    @Override
    protected void run() throws Exception {
        String sep = "=".repeat(72);

        println(sep);
        println("  IAT RECONSTRUCTOR -- Packed/Themida Memory Dumps");
        println("  Program: " + currentProgram.getName());
        println("  Pointer size: " + currentProgram.getDefaultPointerSize() + " bytes");
        println(sep);

        // ---- Pick input file ----
        File mapFile = pickMapFile();
        if (mapFile == null) return;

        // ---- Auto-detect format ----
        String mode = detectFormat(mapFile);
        println("  Input: " + mapFile.getName());
        println("  Mode:  " + mode);

        int txId = currentProgram.startTransaction("IAT Reconstruction");
        boolean committed = false;

        try {
            if ("fixup".equals(mode)) {
                runFixupMode(mapFile);
            } else {
                runApiMapMode(mapFile);
            }
            committed = true;
        } finally {
            currentProgram.endTransaction(txId, committed);
        }

        // ---- Summary ----
        println("\n" + sep);
        println("  RESULT");
        println(sep);
        println("  New labels created: " + resolvedNew);
        println("  Already labeled:    " + alreadyLabeled);

        if (resolvedNew > 0) {
            println("\n  IAT reconstruction done.  Labels prefixed with IAT_<module>_<api>.");
            println("  Next: Run ObservableQuotient (Ctrl+Shift+Q) for full semantic recovery.");
        }
    }

    // ================================================================
    //  MODE B: Live Fixup (direct ghidra_addr -> label mapping)
    // ================================================================

    /**
     * Fixup format (from resolve_iat_live.py):
     *   ghidra_addr \t new_label \t api_name \t module
     *
     * Directly renames/creates symbols at the specified Ghidra addresses.
     * No pointer reading needed -- the Python script already resolved everything.
     */
    private void runFixupMode(File fixupFile) throws Exception {
        SymbolTable symTab = currentProgram.getSymbolTable();
        ExternalManager extMgr = currentProgram.getExternalManager();
        AddressFactory addrFactory = currentProgram.getAddressFactory();

        List<String[]> entries = new ArrayList<>();
        try (BufferedReader br = new BufferedReader(
                new InputStreamReader(new FileInputStream(fixupFile), "UTF-8"))) {
            String line;
            while ((line = br.readLine()) != null) {
                line = line.trim();
                if (line.isEmpty() || line.charAt(0) == '#') continue;
                String[] cols = line.split("\t");
                if (cols.length >= 4) {
                    entries.add(cols);
                }
            }
        }

        println("  Fixup entries: " + entries.size());
        Map<String, Integer> modStats = new TreeMap<>();
        List<String> log = new ArrayList<>();

        for (String[] cols : entries) {
            String addrHex = cols[0].trim();
            String newLabel = cols[1].trim();
            String apiName = cols[2].trim();
            String modName = cols[3].trim();

            if (addrHex.startsWith("0x") || addrHex.startsWith("0X"))
                addrHex = addrHex.substring(2);

            Address addr;
            try {
                addr = addrFactory.getDefaultAddressSpace().getAddress(
                    Long.parseUnsignedLong(addrHex, 16));
            } catch (Exception e) {
                continue;
            }

            // Check existing label
            Symbol existing = symTab.getPrimarySymbol(addr);
            if (existing != null) {
                String en = existing.getName();
                if (!en.startsWith("DAT_") && !en.startsWith("PTR_")
                    && !en.startsWith("ADDR_") && !en.startsWith("LAB_")) {
                    alreadyLabeled++;
                    continue;
                }
                existing.delete();
            }

            // Create label
            symTab.createLabel(addr, newLabel, SourceType.USER_DEFINED);

            // Register external function
            String modShort = stripExt(modName);
            try {
                extMgr.addExtFunction(modShort, apiName, null,
                    SourceType.USER_DEFINED);
            } catch (Exception e) { /* may already exist */ }

            resolvedNew++;
            modStats.merge(modName, 1, Integer::sum);
            log.add(String.format("    0x%s -> %s  (%s!%s)", addrHex, newLabel, modName, apiName));

            monitor.checkCancelled();
        }

        if (!log.isEmpty()) {
            println("\n  RESOLVED (" + resolvedNew + "):");
            for (String l : log) println(l);
        }
        if (!modStats.isEmpty()) {
            println("\n  PER-MODULE:");
            for (Map.Entry<String, Integer> ms : modStats.entrySet())
                println("    " + ms.getKey() + ": " + ms.getValue());
        }
    }

    // ================================================================
    //  MODE A: API Map (pointer value -> API name lookup)
    // ================================================================

    /**
     * API map format (from gen_api_map.py):
     *   hex_address \t api_name \t module
     *
     * Scans DAT_/PTR_ symbols, reads their pointer values,
     * and matches against the API map.
     */
    private void runApiMapMode(File mapFile) throws Exception {
        // Load API map
        Map<Long, String[]> apiMap = new HashMap<>();
        try (BufferedReader br = new BufferedReader(
                new InputStreamReader(new FileInputStream(mapFile), "UTF-8"))) {
            String line;
            while ((line = br.readLine()) != null) {
                line = line.trim();
                if (line.isEmpty() || line.charAt(0) == '#') continue;
                String[] cols = line.split("\t");
                if (cols.length >= 3) {
                    String hex = cols[0].trim();
                    if (hex.startsWith("0x") || hex.startsWith("0X")) hex = hex.substring(2);
                    try {
                        long addr = Long.parseUnsignedLong(hex, 16);
                        apiMap.put(addr, new String[]{cols[1].trim(), cols[2].trim()});
                    } catch (NumberFormatException e) { /* skip */ }
                }
            }
        }
        println("  API map: " + apiMap.size() + " entries");

        if (apiMap.isEmpty()) {
            println("  ERROR: API map is empty.");
            return;
        }

        // Scan DAT_/PTR_ symbols
        int ptrSize = currentProgram.getDefaultPointerSize();
        Memory mem = currentProgram.getMemory();
        SymbolTable symTab = currentProgram.getSymbolTable();
        ExternalManager extMgr = currentProgram.getExternalManager();

        Map<Address, Long> ptrEntries = new LinkedHashMap<>();
        int totalPointers = 0, failedReads = 0;

        SymbolIterator siter = symTab.getAllSymbols(true);
        while (siter.hasNext()) {
            Symbol sym = siter.next();
            String sn = sym.getName();
            if (sn.startsWith("DAT_") || sn.startsWith("PTR_") || sn.startsWith("ADDR_")) {
                Address addr = sym.getAddress();
                try {
                    long val = (ptrSize == 8)
                        ? mem.getLong(addr) : mem.getInt(addr) & 0xFFFFFFFFL;
                    ptrEntries.put(addr, val);
                    totalPointers++;
                } catch (Exception e) { failedReads++; }
            }
            monitor.checkCancelled();
        }

        println("  Pointer entries: " + totalPointers + " (read failures: " + failedReads + ")");

        // Resolve
        Map<String, Integer> modStats = new TreeMap<>();
        List<String> log = new ArrayList<>();
        List<long[]> unresolvedVals = new ArrayList<>();

        for (Map.Entry<Address, Long> e : ptrEntries.entrySet()) {
            Address ptrAddr = e.getKey();
            long value = e.getValue();

            String[] info = apiMap.get(value);
            if (info == null) {
                if (value >= 0x10000L && value < 0x80000000L)
                    unresolvedVals.add(new long[]{ptrAddr.getOffset(), value});
                continue;
            }

            String apiName = info[0];
            String modName = info[1];

            Symbol existing = symTab.getPrimarySymbol(ptrAddr);
            if (existing != null) {
                String en = existing.getName();
                if (!en.startsWith("DAT_") && !en.startsWith("PTR_")
                    && !en.startsWith("ADDR_")) {
                    alreadyLabeled++;
                    continue;
                }
                existing.delete();
            }

            String modShort = stripExt(modName);
            String newLabel = "IAT_" + modShort + "_" + sanitize(apiName);
            symTab.createLabel(ptrAddr, newLabel, SourceType.USER_DEFINED);

            try {
                extMgr.addExtFunction(modShort, apiName, null, SourceType.USER_DEFINED);
            } catch (Exception ex) { /* may already exist */ }

            resolvedNew++;
            modStats.merge(modName, 1, Integer::sum);
            log.add(String.format("    %s -> 0x%08x = %s!%s", ptrAddr, value, modName, apiName));

            monitor.checkCancelled();
        }

        if (!log.isEmpty()) {
            println("\n  RESOLVED (" + resolvedNew + "):");
            for (String l : log) println(l);
        }
        if (!modStats.isEmpty()) {
            println("\n  PER-MODULE:");
            for (Map.Entry<String, Integer> ms : modStats.entrySet())
                println("    " + ms.getKey() + ": " + ms.getValue());
        }

        // Unresolved range analysis
        if (!unresolvedVals.isEmpty()) {
            println("\n  UNRESOLVED RANGES (" + unresolvedVals.size() + " ptrs):");
            unresolvedVals.sort(Comparator.comparingLong(a -> a[1]));
            long GAP = 0x10000L;
            long rStart = unresolvedVals.get(0)[1], rEnd = rStart;
            int rCount = 1;
            for (int i = 1; i < unresolvedVals.size(); i++) {
                long val = unresolvedVals.get(i)[1];
                if (val - rEnd > GAP) {
                    if (rCount >= 3)
                        println(String.format("    0x%08x--0x%08x  %d ptrs (module @ 0x%08x?)",
                            rStart, rEnd, rCount, rStart & 0xFFFF0000L));
                    rStart = val; rCount = 1;
                } else { rCount++; }
                rEnd = val;
            }
            if (rCount >= 3)
                println(String.format("    0x%08x--0x%08x  %d ptrs (module @ 0x%08x?)",
                    rStart, rEnd, rCount, rStart & 0xFFFF0000L));
        }
    }

    // ================================================================
    //  Helpers
    // ================================================================

    private File pickMapFile() throws Exception {
        if (isRunningHeadless()) {
            String[] args = getScriptArgs();
            if (args.length > 0) {
                File f = new File(args[0]);
                if (f.exists()) return f;
                println("  ERROR: File not found: " + args[0]);
            } else {
                println("  ERROR: Headless mode requires script arg: path to .tsv file");
            }
            return null;
        }
        File f = askFile("Select API Map or Fixup File (.tsv)", "Open");
        if (f == null || !f.exists()) {
            println("  No file selected.");
            return null;
        }
        return f;
    }

    /**
     * Detect file format by looking at header comments.
     * "# FORMAT: ghidra_addr" -> fixup mode
     * Otherwise -> api_map mode
     */
    private String detectFormat(File f) throws IOException {
        try (BufferedReader br = new BufferedReader(
                new InputStreamReader(new FileInputStream(f), "UTF-8"))) {
            String line;
            int checked = 0;
            while ((line = br.readLine()) != null && checked < 10) {
                if (line.contains("FORMAT: ghidra_addr") || line.contains("Live Fixup"))
                    return "fixup";
                checked++;
            }
        }
        return "apimap";
    }

    private static String stripExt(String name) {
        int dot = name.lastIndexOf('.');
        return dot > 0 ? name.substring(0, dot) : name;
    }

    private static String sanitize(String s) {
        return s.replaceAll("[^A-Za-z0-9_]", "_");
    }
}
