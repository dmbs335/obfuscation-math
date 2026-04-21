//Headless runner for ObservableQuotient -- analyzes top N largest functions
//@author ObfuscationMath
//@category Deobfuscation

import ghidra.app.script.GhidraScript;
import ghidra.program.model.block.BasicBlockModel;
import ghidra.program.model.block.CodeBlock;
import ghidra.program.model.block.CodeBlockIterator;
import ghidra.program.model.block.CodeBlockReference;
import ghidra.program.model.block.CodeBlockReferenceIterator;
import ghidra.program.model.listing.Function;
import ghidra.program.model.listing.FunctionIterator;
import ghidra.program.model.listing.Instruction;
import ghidra.program.model.listing.InstructionIterator;
import ghidra.program.model.listing.CodeUnit;
import ghidra.program.model.address.Address;
import ghidra.program.model.address.AddressSetView;
import ghidra.program.model.symbol.FlowType;
import ghidra.program.model.symbol.Reference;
import ghidra.program.model.symbol.Symbol;

import java.util.*;

public class RunQuotientHeadless extends GhidraScript {

    // ================================================================
    // Data structures (same as ObservableQuotient)
    // ================================================================

    private static class Edge {
        final String action;
        final String target;
        Edge(String action, String target) {
            this.action = action;
            this.target = target;
        }
    }

    private Map<String, List<Edge>> graph;
    private Map<String, String> blockActions;
    private Map<String, Integer> partition;

    // ================================================================
    // Entry point
    // ================================================================

    @Override
    protected void run() throws Exception {
        int maxFuncs = 10; // analyze top 10 largest functions
        String[] args = getScriptArgs();
        if (args.length > 0) {
            try { maxFuncs = Integer.parseInt(args[0]); } catch (Exception e) {}
        }

        println("=".repeat(72));
        println("  P/~o* Headless Quotient Analysis");
        println("  Program: " + currentProgram.getName());
        println("  Analyzing top " + maxFuncs + " largest functions");
        println("=".repeat(72));

        // Collect all functions sorted by body size (descending)
        List<Function> allFuncs = new ArrayList<>();
        FunctionIterator fiter = currentProgram.getFunctionManager().getFunctions(true);
        while (fiter.hasNext()) {
            Function f = fiter.next();
            if (!f.isThunk() && !f.isExternal()) {
                allFuncs.add(f);
            }
        }
        allFuncs.sort((a, b) -> Long.compare(
            b.getBody().getNumAddresses(), a.getBody().getNumAddresses()));

        println("  Total functions: " + allFuncs.size());
        println("");

        // Analyze top N
        int count = 0;
        for (Function func : allFuncs) {
            if (count >= maxFuncs) break;
            count++;

            try {
                analyzeFunction(func, count);
            } catch (Exception e) {
                println("  ERROR analyzing " + func.getName() + ": " + e.getMessage());
            }
            println("");
            monitor.checkCancelled();
        }

        // Global summary
        println("=".repeat(72));
        println("  ANALYSIS COMPLETE: " + count + " functions analyzed");
        println("=".repeat(72));
    }

    private void analyzeFunction(Function func, int idx) throws Exception {
        String sep = "-".repeat(72);
        println(sep);
        println("  [" + idx + "] " + func.getName() + " @ " + func.getEntryPoint());
        println("      Body: " + func.getBody().getNumAddresses() + " bytes");
        println(sep);

        // Build CFG
        buildCFG(func);

        int totalBlocks = graph.size() - 1; // exclude HALT
        if (totalBlocks == 0) {
            println("      (no blocks)");
            return;
        }

        int tauEdges = 0, visEdges = 0, tauBlocks = 0, visBlocks = 0;
        for (Map.Entry<String, List<Edge>> entry : graph.entrySet()) {
            if ("HALT".equals(entry.getKey())) continue;
            boolean hasVis = blockActions.containsKey(entry.getKey());
            if (hasVis) visBlocks++; else tauBlocks++;
            for (Edge e : entry.getValue()) {
                if (e.action == null) tauEdges++; else visEdges++;
            }
        }

        Set<String> uniqueActions = new TreeSet<>(blockActions.values());
        println("      Blocks: " + totalBlocks + " (" + visBlocks + " visible, " + tauBlocks + " tau)");
        println("      Edges:  " + (tauEdges + visEdges) + " (" + visEdges + " vis, " + tauEdges + " tau)");
        println("      Actions: " + uniqueActions);

        // Run partition refinement
        Map<Integer, List<String>> classes = runPartitionRefinement();

        // Classify
        Set<String> reachable = fullReachable(func.getEntryPoint().toString());
        int semantic = 0, noise = 0, dead = 0;

        for (Map.Entry<Integer, List<String>> entry : classes.entrySet()) {
            List<String> members = entry.getValue();
            boolean anyReachable = members.stream().anyMatch(reachable::contains);
            boolean hasAction = members.stream().anyMatch(blockActions::containsKey);

            if (!anyReachable) dead++;
            else if (!hasAction) noise++;
            else semantic++;
        }

        // Print quotient graph
        println("");
        println("      QUOTIENT GRAPH:");
        int qEdges = 0;
        Set<String> seen = new HashSet<>();
        Map<Integer, String> classLabels = new HashMap<>();

        for (Map.Entry<Integer, List<String>> entry : classes.entrySet()) {
            int cls = entry.getKey();
            Set<String> acts = new TreeSet<>();
            boolean anyReach = entry.getValue().stream().anyMatch(reachable::contains);
            for (String m : entry.getValue()) {
                String a = blockActions.get(m);
                if (a != null) acts.add(a);
            }
            if (!anyReach) classLabels.put(cls, "DEAD");
            else if (acts.isEmpty()) classLabels.put(cls, "TAU");
            else classLabels.put(cls, String.join("/", acts));
        }

        for (Map.Entry<Integer, List<String>> entry : classes.entrySet()) {
            int cls = entry.getKey();
            String repr = entry.getValue().get(0);
            Set<String> preClosure = tauClosure(Collections.singleton(repr));

            for (String mid : preClosure) {
                for (Edge edge : graph.getOrDefault(mid, Collections.emptyList())) {
                    if (edge.action != null) {
                        Set<String> postClosure = tauClosure(Collections.singleton(edge.target));
                        for (String s : postClosure) {
                            Integer tc = partition.get(s);
                            if (tc != null) {
                                String key = cls + "|" + edge.action + "|" + tc;
                                if (seen.add(key)) {
                                    println("        [" + classLabels.getOrDefault(cls, "?") +
                                            "] ==" + edge.action + "==> [" +
                                            classLabels.getOrDefault(tc, "?") + "]");
                                    qEdges++;
                                }
                            }
                        }
                    }
                }
            }
        }

        // Summary
        double compression = (1.0 - (double) classes.size() / totalBlocks) * 100.0;
        println("");
        println("      RESULT: " + totalBlocks + " blocks -> " + classes.size() + " classes " +
                "(" + semantic + " semantic, " + noise + " noise, " + dead + " dead)");
        println("      Quotient edges: " + qEdges);
        println("      Compression: " + String.format("%.1f%%", compression));

        if (noise > 0) {
            println("      >> " + noise + " noise classes = dispatchers/trampolines/opaque predicates absorbed by tau");
        }
        if (dead > 0) {
            println("      >> " + dead + " dead code classes = unreachable blocks");
        }
    }

    // ================================================================
    // CFG + Classification (same logic as ObservableQuotient)
    // ================================================================

    private void buildCFG(Function func) throws Exception {
        graph = new LinkedHashMap<>();
        blockActions = new HashMap<>();

        BasicBlockModel bbModel = new BasicBlockModel(currentProgram);
        AddressSetView body = func.getBody();

        Set<String> knownBlocks = new LinkedHashSet<>();
        CodeBlockIterator iter1 = bbModel.getCodeBlocksContaining(body, monitor);
        while (iter1.hasNext()) {
            CodeBlock block = iter1.next();
            String addr = block.getFirstStartAddress().toString();
            knownBlocks.add(addr);
            graph.put(addr, new ArrayList<>());
        }
        graph.put("HALT", new ArrayList<>());

        CodeBlockIterator iter2 = bbModel.getCodeBlocksContaining(body, monitor);
        while (iter2.hasNext()) {
            CodeBlock block = iter2.next();
            String srcAddr = block.getFirstStartAddress().toString();

            String action = classifyBlock(block);
            if (action != null) blockActions.put(srcAddr, action);

            List<Edge> edges = graph.get(srcAddr);
            boolean hasSucc = false;

            CodeBlockReferenceIterator destIter = block.getDestinations(monitor);
            while (destIter.hasNext()) {
                CodeBlockReference ref = destIter.next();
                FlowType flow = ref.getFlowType();
                if (flow.isCall()) continue;

                Address destAddr = ref.getDestinationAddress();
                String target = knownBlocks.contains(destAddr.toString())
                    ? destAddr.toString() : resolveBlock(destAddr, knownBlocks, bbModel);
                edges.add(new Edge(action, target));
                hasSucc = true;
            }
            if (!hasSucc) edges.add(new Edge(action, "HALT"));
        }
    }

    private String resolveBlock(Address addr, Set<String> known, BasicBlockModel bbModel) throws Exception {
        CodeBlock c = bbModel.getFirstCodeBlockContaining(addr, monitor);
        if (c != null) {
            String ca = c.getFirstStartAddress().toString();
            if (known.contains(ca)) return ca;
        }
        return "HALT";
    }

    private String classifyBlock(CodeBlock block) {
        List<String> actions = new ArrayList<>();
        InstructionIterator iter = currentProgram.getListing().getInstructions(block, true);
        while (iter.hasNext()) {
            Instruction instr = iter.next();
            FlowType flow = instr.getFlowType();

            if (flow.isCall()) {
                String resolved = null;
                Address[] flows = instr.getFlows();
                if (flows != null) {
                    for (Address target : flows) {
                        resolved = resolveCallDeep(target, 3);
                        if (resolved != null) break;
                    }
                }
                if (resolved == null) resolved = resolveIndirectCall(instr);
                if (resolved != null && !actions.contains(resolved))
                    actions.add(resolved);
            }

            String mn = instr.getMnemonicString().toUpperCase();
            if (flow.isTerminal() && (mn.startsWith("RET") || mn.equals("RETN"))) {
                if (!actions.contains("return")) actions.add("return");
            }
            if (mn.equals("SYSCALL") || mn.equals("SYSENTER") || mn.equals("INT")) {
                if (!actions.contains("syscall")) actions.add("syscall");
            }
        }
        return actions.isEmpty() ? null : String.join(";", actions);
    }

    private String resolveCallDeep(Address target, int depth) {
        if (depth <= 0) return null;
        Function func = getFunctionAt(target);
        if (func == null) return null;
        if (func.isExternal()) return func.getName();
        if (func.isThunk()) {
            Function thunked = func.getThunkedFunction(true);
            if (thunked != null) return thunked.getName();
        }
        String name = func.getName();
        if (name != null && !name.startsWith("FUN_") && !name.startsWith("LAB_")
            && !name.startsWith("thunk_") && !name.startsWith("switchD_")
            && !name.startsWith("caseD_") && !name.equals("entry")) {
            return name;
        }
        // Chase small trampolines (JMP wrappers)
        Instruction first = getInstructionAt(target);
        if (first != null) {
            int count = 0;
            Instruction cur = first;
            while (cur != null && count < 4) {
                count++;
                FlowType ft = cur.getFlowType();
                if (ft.isUnConditional() && ft.isJump()) {
                    Address[] jf = cur.getFlows();
                    if (jf != null && jf.length > 0) {
                        String deep = resolveCallDeep(jf[0], depth - 1);
                        if (deep != null) return deep;
                        Symbol sym = currentProgram.getSymbolTable().getPrimarySymbol(jf[0]);
                        if (sym != null && !sym.getName().startsWith("FUN_")
                            && !sym.getName().startsWith("LAB_"))
                            return sym.getName();
                    }
                    break;
                }
                cur = cur.getNext();
            }
        }
        return null;
    }

    private String resolveIndirectCall(Instruction instr) {
        Reference[] refs = instr.getReferencesFrom();
        for (Reference ref : refs) {
            Address toAddr = ref.getToAddress();
            Symbol sym = currentProgram.getSymbolTable().getPrimarySymbol(toAddr);
            if (sym != null) {
                String sname = sym.getName();
                if (sname.startsWith("DAT_") || sname.startsWith("PTR_") || sname.startsWith("ADDR_")) {
                    try {
                        long ptrValue = currentProgram.getDefaultPointerSize() == 8
                            ? currentProgram.getMemory().getLong(toAddr)
                            : currentProgram.getMemory().getInt(toAddr) & 0xFFFFFFFFL;
                        Address apiAddr = toAddr.getNewAddress(ptrValue);
                        Symbol apiSym = currentProgram.getSymbolTable().getPrimarySymbol(apiAddr);
                        if (apiSym != null && !apiSym.getName().startsWith("FUN_")
                            && !apiSym.getName().startsWith("LAB_")
                            && !apiSym.getName().startsWith("DAT_"))
                            return apiSym.getName();
                        Function apiFunc = getFunctionAt(apiAddr);
                        if (apiFunc != null && apiFunc.isExternal())
                            return apiFunc.getName();
                    } catch (Exception e) { /* skip */ }
                } else if (!sname.startsWith("FUN_") && !sname.startsWith("LAB_")) {
                    return sname;
                }
            }
            Function tf = getFunctionAt(toAddr);
            if (tf != null) {
                String r = resolveCallDeep(toAddr, 2);
                if (r != null) return r;
            }
        }
        return null;
    }

    // ================================================================
    // Partition refinement
    // ================================================================

    private Set<String> tauClosure(Set<String> starts) {
        Set<String> visited = new HashSet<>(starts);
        Deque<String> queue = new ArrayDeque<>(starts);
        while (!queue.isEmpty()) {
            String node = queue.poll();
            for (Edge e : graph.getOrDefault(node, Collections.emptyList())) {
                if (e.action == null && visited.add(e.target)) queue.add(e.target);
            }
        }
        return visited;
    }

    private Set<String> fullReachable(String start) {
        Set<String> visited = new HashSet<>();
        visited.add(start);
        Deque<String> queue = new ArrayDeque<>();
        queue.add(start);
        while (!queue.isEmpty()) {
            String node = queue.poll();
            for (Edge e : graph.getOrDefault(node, Collections.emptyList())) {
                if (visited.add(e.target)) queue.add(e.target);
            }
        }
        return visited;
    }

    private String weakSignature(String node) {
        Set<String> pre = tauClosure(Collections.singleton(node));
        TreeSet<String> parts = new TreeSet<>();
        for (String mid : pre) {
            for (Edge e : graph.getOrDefault(mid, Collections.emptyList())) {
                if (e.action != null) {
                    Set<String> post = tauClosure(Collections.singleton(e.target));
                    TreeSet<Integer> cls = new TreeSet<>();
                    for (String s : post) {
                        Integer c = partition.get(s);
                        if (c != null) cls.add(c);
                    }
                    parts.add(e.action + "->" + cls);
                }
            }
        }
        return parts.toString();
    }

    private Map<Integer, List<String>> runPartitionRefinement() throws Exception {
        partition = new HashMap<>();
        List<String> nodes = new ArrayList<>(graph.keySet());
        for (String n : nodes) partition.put(n, 0);

        int round = 0;
        while (true) {
            monitor.checkCancelled();
            Map<Integer, List<String>> groups = new TreeMap<>();
            for (String n : nodes)
                groups.computeIfAbsent(partition.get(n), k -> new ArrayList<>()).add(n);

            Map<String, Integer> newPart = new HashMap<>();
            int nextId = 0;
            Map<String, Integer> sigMap = new HashMap<>();

            for (int cid : groups.keySet()) {
                for (String n : groups.get(cid)) {
                    String sig = cid + "|" + weakSignature(n);
                    Integer assigned = sigMap.get(sig);
                    if (assigned == null) { assigned = nextId++; sigMap.put(sig, assigned); }
                    newPart.put(n, assigned);
                }
            }

            if (newPart.equals(partition)) {
                println("      Refinement: " + round + " rounds -> " +
                        new HashSet<>(partition.values()).size() + " classes");
                break;
            }
            partition = newPart;
            round++;
            if (round > 100) break;
        }

        Map<Integer, List<String>> result = new TreeMap<>();
        for (Map.Entry<String, Integer> e : partition.entrySet())
            result.computeIfAbsent(e.getValue(), k -> new ArrayList<>()).add(e.getKey());
        for (List<String> m : result.values()) Collections.sort(m);
        return result;
    }
}
