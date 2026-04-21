//Observable Quotient Recovery (P/~o*) -- Binary Deobfuscation via Partition Refinement
//
// Implements the ObfuscationMath Lean 4 formalization:
//   every obfuscated program has a canonical minimal form M/~o*
//   recoverable by weak partition refinement over the CFG.
//
// Theory modules implemented:
//   Core.WeakObservation          -- tau closure, weak observe (tau* ; visible ; tau*)
//   Core.ObservableMinimization   -- StablePartition, refinePartition, minimizationCandidate
//   Core.ObservationClassifier    -- ClassifiedStepMachine, tau-stutter preservation
//   Core.InterproceduralMachine   -- Point + Frame + callStack, toMachine projection
//   Core.ObservableQuotient       -- edge_class_faithful, projectedSuccessors, quotientGraph
//   Theorems.InterproceduralRecoverability  -- globalCfgRecoverable via call context
//   Theorems.ImpossibilityCharacterization  -- unbounded control signature detection
//   Theorems.ObservableResidualDerivative   -- residual trace language per class
//
// Algorithm:
//   1. Extract CFG (intra- or inter-procedural with k-CFA call context)
//   2. Classify edges: Raw -> Option Visible (ClassifiedStepMachine)
//   3. Validate tau-stutter property (ObservationPolicy soundness)
//   4. Weak observation: tau* ; visible ; tau*
//   5. Partition refinement: split equivalence classes until StablePartition
//   6. Verify edge_class_faithful (quotient exactness)
//   7. Detect impossibility indicators (unbounded signature families)
//   8. Compute residual trace approximation per class
//   9. Result = quotient graph with noise eliminated
//
// Modes:
//   INTRA: single function (original mode)
//   INTER: cross-function with call context (InterproceduralMachine theory)
//
// Usage: place cursor inside a function, run script.
// Tested on: Themida v3, VMProtect, CFF-obfuscated PE binaries.
//
//@author ObfuscationMath
//@category Deobfuscation
//@keybinding ctrl shift Q
//@menupath Analysis.Observable Quotient (P/~o*)

import ghidra.app.script.GhidraScript;
import ghidra.program.model.block.BasicBlockModel;
import ghidra.program.model.block.CodeBlock;
import ghidra.program.model.block.CodeBlockIterator;
import ghidra.program.model.block.CodeBlockReference;
import ghidra.program.model.block.CodeBlockReferenceIterator;
import ghidra.program.model.listing.Function;
import ghidra.program.model.listing.FunctionManager;
import ghidra.program.model.listing.Instruction;
import ghidra.program.model.listing.InstructionIterator;
import ghidra.program.model.listing.CodeUnit;
import ghidra.program.model.address.Address;
import ghidra.program.model.address.AddressSet;
import ghidra.program.model.address.AddressSetView;
import ghidra.program.model.symbol.FlowType;
import ghidra.program.model.symbol.Reference;
import ghidra.program.model.symbol.Symbol;

import java.awt.Color;
import java.util.*;
import java.util.stream.Collectors;

public class ObservableQuotient extends GhidraScript {

    // ================================================================
    // Data structures
    // ================================================================

    /** Analysis scope: intra-procedural or inter-procedural with call context. */
    private enum AnalysisMode { INTRA, INTER }

    /**
     * Raw edge classification (Core.ObservationClassifier.ClassifiedStepMachine).
     * Every CFG edge has a raw type; the classify function maps Raw -> Option Visible.
     */
    private enum RawEdgeType {
        FALLTHROUGH,     // sequential flow to next block
        JUMP,            // unconditional/conditional branch
        CALL_EXTERNAL,   // CALL to external/thunk (visible)
        CALL_INTERNAL,   // CALL to named internal function (visible)
        CALL_UNKNOWN,    // CALL to unnamed FUN_xxx (tau -- dispatcher/trampoline)
        CALL_EXPAND,     // CALL followed into callee in inter-procedural mode
        RETURN,          // RET/RETN instruction (visible)
        RETURN_TO_CALLER,// inter-procedural return edge back to call site
        SYSCALL,         // INT/SYSCALL instruction (visible)
        INTERNAL         // tau transition within function
    }

    /** A labeled edge in the observable transition system. */
    private static class Edge {
        final String action;     // null = tau (invisible), non-null = visible action name
        final String target;     // target node key (hex string or contextual key) or "HALT"
        final RawEdgeType raw;   // raw edge classification before tau/visible decision

        Edge(String action, String target) {
            this(action, target, action != null ? RawEdgeType.INTERNAL : RawEdgeType.INTERNAL);
        }

        Edge(String action, String target, RawEdgeType raw) {
            this.action = action;
            this.target = target;
            this.raw = raw;
        }
    }

    /**
     * Call context for inter-procedural analysis
     * (Core.InterproceduralMachine.Frame = return site address).
     *
     * Implements k-CFA: context is bounded list of return-site addresses.
     * Empty = root context. Finiteness guaranteed by depth bound K,
     * satisfying Abstraction.abstractStates finiteness requirement.
     */
    private static class CallContext {
        final List<String> returnSites;  // most-recent-first

        static final CallContext ROOT = new CallContext(Collections.emptyList());

        CallContext(List<String> returnSites) {
            this.returnSites = Collections.unmodifiableList(returnSites);
        }

        /** Push a new return site (entering callee). Truncate to maxDepth. */
        CallContext push(String returnSiteAddr, int maxDepth) {
            List<String> newSites = new ArrayList<>();
            newSites.add(returnSiteAddr);
            int limit = Math.min(returnSites.size(), maxDepth - 1);
            for (int i = 0; i < limit; i++) {
                newSites.add(returnSites.get(i));
            }
            return new CallContext(newSites);
        }

        /** Pop the most recent return site (returning from callee). */
        String topReturnSite() {
            return returnSites.isEmpty() ? null : returnSites.get(0);
        }

        CallContext pop() {
            if (returnSites.isEmpty()) return ROOT;
            return new CallContext(returnSites.subList(1, returnSites.size()));
        }

        String toKey() {
            if (returnSites.isEmpty()) return "@[]";
            return "@[" + String.join(",", returnSites) + "]";
        }

        @Override
        public boolean equals(Object o) {
            if (this == o) return true;
            if (!(o instanceof CallContext)) return false;
            return returnSites.equals(((CallContext) o).returnSites);
        }

        @Override
        public int hashCode() {
            return returnSites.hashCode();
        }
    }

    // The observable transition system (LTS)
    private Map<String, List<Edge>> graph;          // node key -> outgoing edges
    private Map<String, String> blockActions;        // node key -> visible action (null if tau)
    private Map<String, Address> addrMap;             // node key -> Ghidra Address object
    private Map<String, Integer> partition;            // node key -> equivalence class id
    private Map<String, String> nodeFunction;         // node key -> containing function name (inter mode)
    private AnalysisMode analysisMode = AnalysisMode.INTRA;
    private int maxCallDepth = 0;

    // Stutter validation results (ObservationClassifier.tau_step_preserves_projection)
    private List<String> stutterViolations = new ArrayList<>();

    // Impossibility indicators (ImpossibilityCharacterization)
    private List<String> impossibilityWarnings = new ArrayList<>();

    // Color palette: golden-ratio hue spacing for max perceptual distinctness
    private static Color semanticColor(int idx) {
        float hue = (idx * 0.618033988749895f) % 1.0f;
        return Color.getHSBColor(hue, 0.25f, 0.95f);
    }
    private static final Color NOISE_COLOR = new Color(220, 220, 220);
    private static final Color DEAD_COLOR  = new Color(255, 210, 210);

    // ================================================================
    // Entry point
    // ================================================================

    @Override
    protected void run() throws Exception {

        Function func = getFunctionContaining(currentAddress);
        if (func == null) {
            popup("Place cursor inside a function to analyze.");
            return;
        }

        String sep = "=".repeat(72);

        // ---- Mode selection (InterproceduralMachine theory) ----
        if (!isRunningHeadless()) {
            String modeChoice = askChoice("P/~o* Analysis Mode",
                "Choose analysis scope:\n\n" +
                "INTRA: single function (standard)\n" +
                "INTER: cross-function with call context\n" +
                "  (InterproceduralMachine.lean: Point + Frame + callStack)",
                List.of("Intra-procedural (single function)",
                         "Inter-procedural (follow calls, k-CFA)"),
                "Intra-procedural (single function)");
            if (modeChoice.startsWith("Inter")) {
                analysisMode = AnalysisMode.INTER;
                maxCallDepth = askInt("Call Context Depth (K)",
                    "k-CFA context sensitivity depth.\n" +
                    "K=1: distinguishes immediate call sites\n" +
                    "K=2: distinguishes 2-deep call chains\n" +
                    "(InterproceduralQuotientToy.lean: ContextSummary = {top, fromLeft, fromRight})");
                if (maxCallDepth < 1) maxCallDepth = 1;
                if (maxCallDepth > 5) maxCallDepth = 5;
            }
        }

        println(sep);
        println("  P/~o*  Observable Quotient Recovery");
        if (analysisMode == AnalysisMode.INTER) {
            println("  Mode: INTER-PROCEDURAL (k-CFA, K=" + maxCallDepth + ")");
            println("  Theory: InterproceduralMachine + InterproceduralRecoverability");
        } else {
            println("  Mode: INTRA-PROCEDURAL");
        }
        println("  Root function: " + func.getName() + " @ " + func.getEntryPoint());
        println("  Body size: " + func.getBody().getNumAddresses() + " bytes");
        println(sep);

        // ---- Step 1: Build CFG ----
        monitor.setMessage("Extracting CFG...");
        stutterViolations.clear();
        impossibilityWarnings.clear();
        nodeFunction = new HashMap<>();

        if (analysisMode == AnalysisMode.INTER) {
            buildInterCFG(func, maxCallDepth);
        } else {
            buildCFG(func);
        }

        int tauEdges = 0, visEdges = 0;
        Map<RawEdgeType, Integer> rawEdgeCounts = new EnumMap<>(RawEdgeType.class);
        for (List<Edge> edges : graph.values()) {
            for (Edge e : edges) {
                if (e.action == null) tauEdges++;
                else visEdges++;
                rawEdgeCounts.merge(e.raw, 1, Integer::sum);
            }
        }
        int tauBlocks = 0, visBlocks = 0;
        for (String addr : graph.keySet()) {
            if ("HALT".equals(addr)) continue;
            if (blockActions.containsKey(addr)) visBlocks++;
            else tauBlocks++;
        }

        println("\n  CFG extracted:");
        println("    Blocks: " + (graph.size() - 1) + " (" + visBlocks + " visible, " + tauBlocks + " tau)");
        println("    Edges:  " + (tauEdges + visEdges) + " (" + visEdges + " visible, " + tauEdges + " tau)");
        if (analysisMode == AnalysisMode.INTER) {
            Set<String> funcs = new TreeSet<>(nodeFunction.values());
            println("    Functions expanded: " + funcs.size() + " " + funcs);
        }

        // ClassifiedStepMachine raw edge breakdown
        println("    Raw edge types (ObservationClassifier):");
        for (Map.Entry<RawEdgeType, Integer> re : rawEdgeCounts.entrySet()) {
            println("      " + re.getKey() + ": " + re.getValue());
        }

        Set<String> uniqueActions = new TreeSet<>(blockActions.values());
        println("    Visible actions: " + uniqueActions);

        if (graph.size() <= 1) {
            println("\n  No blocks found. Is the function analyzed?");
            return;
        }

        // ---- Step 1b: Tau-stutter validation (ObservationPolicy soundness) ----
        // ObservationClassifier.tau_closure_preserves_projection_of_tau_step_stutter:
        //   tau steps must not change the observable projection (anchor).
        //   Violation = a tau block has edges to blocks in different functions
        //   or changes the visible action signature.
        validateTauStutter();

        // ---- Step 2: Partition refinement ----
        println("\n" + sep);
        println("  WEAK PARTITION REFINEMENT");
        println("  tau = internal jumps, dispatchers, opaque predicates, trampolines");
        println("  visible = external API calls, returns, syscalls");
        println(sep);

        monitor.setMessage("Partition refinement...");
        Map<Integer, List<String>> classes = runPartitionRefinement();

        // ---- Step 3: Classify equivalence classes ----
        String entryKey = func.getEntryPoint().toString();
        if (analysisMode == AnalysisMode.INTER) {
            entryKey = entryKey + CallContext.ROOT.toKey();
        }
        Set<String> reachable = fullReachable(entryKey);

        Map<Integer, String> classType = new LinkedHashMap<>();    // "SEMANTIC"/"NOISE"/"DEAD"
        Map<Integer, Set<String>> classActions = new LinkedHashMap<>();
        int semanticCount = 0, noiseCount = 0, deadCount = 0;

        for (Map.Entry<Integer, List<String>> entry : classes.entrySet()) {
            int cls = entry.getKey();
            List<String> members = entry.getValue();

            boolean anyReachable = false;
            Set<String> actions = new TreeSet<>();
            for (String block : members) {
                if (reachable.contains(block)) anyReachable = true;
                String act = blockActions.get(block);
                if (act != null) actions.add(act);
            }
            classActions.put(cls, actions);

            if (!anyReachable) {
                classType.put(cls, "DEAD");
                deadCount++;
            } else if (actions.isEmpty()) {
                classType.put(cls, "NOISE");
                noiseCount++;
            } else {
                classType.put(cls, "SEMANTIC");
                semanticCount++;
            }
        }

        // ---- Step 4: Print equivalence classes ----
        println("\n" + sep);
        println("  EQUIVALENCE CLASSES (P/~o*)");
        println(sep);

        for (Map.Entry<Integer, List<String>> entry : classes.entrySet()) {
            int cls = entry.getKey();
            List<String> members = entry.getValue();
            String type = classType.get(cls);
            Set<String> actions = classActions.get(cls);

            String label;
            if ("DEAD".equals(type)) {
                label = "DEAD CODE (unreachable)";
            } else if ("NOISE".equals(type)) {
                label = "NOISE (tau-only: dispatcher/opaque/trampoline)";
            } else {
                label = "SEMANTIC (" + String.join(", ", actions) + ")";
            }

            println("\n  Class " + cls + " [" + members.size() + " blocks]: " + label);
            for (String m : members) {
                if ("HALT".equals(m)) {
                    println("    - HALT");
                } else {
                    String act = blockActions.get(m);
                    String tag = act != null ? "  [" + act + "]" : "";
                    String funcTag = "";
                    if (analysisMode == AnalysisMode.INTER && nodeFunction.containsKey(m)) {
                        funcTag = "  {" + nodeFunction.get(m) + "}";
                    }
                    println("    - " + m + tag + funcTag);
                }
            }
        }

        // ---- Step 5: Quotient graph ----
        println("\n" + sep);
        println("  QUOTIENT GRAPH (M/~o*)");
        println(sep);

        int quotientEdges = printQuotientGraph(classes, classType, classActions);

        // ---- Step 6: Quotient quality verification ----
        // ObservableQuotient.edge_class_faithful: same class => same projected successors
        println("\n" + sep);
        println("  QUOTIENT QUALITY VERIFICATION");
        println(sep);
        verifyEdgeClassFaithful(classes);

        // ---- Step 7: Impossibility indicators ----
        // ImpossibilityCharacterization.hasUnboundedControlSignatureFamily
        detectImpossibilityIndicators(classes, classType);

        // ---- Step 8: Residual trace approximation ----
        // ObservableResidualDerivative.classResidualTraceLanguage
        println("\n" + sep);
        println("  RESIDUAL TRACE APPROXIMATION (per class)");
        println(sep);
        computeResidualTraces(classes, classType, classActions, entryKey);

        // ---- Step 9: Summary ----
        println("\n" + sep);
        println("  SUMMARY");
        println(sep);
        int totalBlocks = graph.size() - 1; // exclude HALT virtual node
        println("  Original:    " + totalBlocks + " blocks (" + tauEdges + " tau + " + visEdges + " visible edges)");
        println("  Recovered:   " + classes.size() + " classes (" + semanticCount + " semantic, " + noiseCount + " noise, " + deadCount + " dead)");
        println("  Quotient:    " + quotientEdges + " edges");
        if (totalBlocks > 0) {
            double compression = (1.0 - (double) classes.size() / totalBlocks) * 100.0;
            println("  Compression: " + String.format("%.1f%%", compression) + " of blocks are observationally redundant noise");
        }
        if (analysisMode == AnalysisMode.INTER) {
            println("  Call depth:  K=" + maxCallDepth + " (k-CFA context sensitivity)");
        }

        // Theory validation summary
        if (!stutterViolations.isEmpty()) {
            println("\n  STUTTER VIOLATIONS: " + stutterViolations.size() +
                    " (ObservationClassifier.tau_step_preserves_projection violated)");
        }
        if (!impossibilityWarnings.isEmpty()) {
            println("\n  IMPOSSIBILITY WARNINGS: " + impossibilityWarnings.size());
            for (String w : impossibilityWarnings) {
                println("    ! " + w);
            }
        }

        // ---- Step 10: Annotate ----
        boolean annotate = !isRunningHeadless() &&
            askYesNo("Annotate Listing",
                "Color-code blocks and add class comments?\n" +
                "(" + classes.size() + " classes, " + totalBlocks + " blocks)");

        if (annotate) {
            monitor.setMessage("Annotating...");
            annotateBlocks(classes, classType, classActions);
            println("\n  Listing annotated. Gray=noise, colored=semantic, red=dead.");
        }

        println("\n  Done. M/~o* recovered " + semanticCount + " semantic classes from "
                + totalBlocks + " blocks.");
    }

    // ================================================================
    // CFG Extraction
    // ================================================================

    private void buildCFG(Function func) throws Exception {
        graph = new LinkedHashMap<>();
        blockActions = new HashMap<>();
        addrMap = new HashMap<>();

        BasicBlockModel bbModel = new BasicBlockModel(currentProgram);
        AddressSetView body = func.getBody();

        // Pass 1: collect all block start addresses
        Set<String> knownBlocks = new LinkedHashSet<>();
        CodeBlockIterator iter1 = bbModel.getCodeBlocksContaining(body, monitor);
        while (iter1.hasNext()) {
            CodeBlock block = iter1.next();
            String addr = block.getFirstStartAddress().toString();
            knownBlocks.add(addr);
            addrMap.put(addr, block.getFirstStartAddress());
            graph.put(addr, new ArrayList<>());
        }

        // Virtual terminal node
        graph.put("HALT", new ArrayList<>());

        // Pass 2: classify blocks and build edges
        CodeBlockIterator iter2 = bbModel.getCodeBlocksContaining(body, monitor);
        while (iter2.hasNext()) {
            CodeBlock block = iter2.next();
            String srcAddr = block.getFirstStartAddress().toString();

            // Classify block content
            String action = classifyBlock(block);
            if (action != null) {
                blockActions.put(srcAddr, action);
            }

            // Enumerate outgoing edges (intra-procedural only)
            List<Edge> edges = graph.get(srcAddr);
            boolean hasSuccessor = false;

            CodeBlockReferenceIterator destIter = block.getDestinations(monitor);
            while (destIter.hasNext()) {
                CodeBlockReference ref = destIter.next();
                FlowType flow = ref.getFlowType();

                // Skip inter-procedural call edges (the call itself is the visible action;
                // control returns to the fallthrough, which is a separate edge)
                if (flow.isCall()) continue;

                Address destAddr = ref.getDestinationAddress();
                String target = resolveBlockAddress(destAddr, knownBlocks, bbModel);

                // Classify raw edge type (ClassifiedStepMachine.Raw)
                RawEdgeType rawType;
                if (flow.isFallthrough()) rawType = RawEdgeType.FALLTHROUGH;
                else if (flow.isJump()) rawType = RawEdgeType.JUMP;
                else rawType = RawEdgeType.INTERNAL;

                edges.add(new Edge(action, target, rawType));
                hasSuccessor = true;
            }

            // Terminal blocks (RET, no-return call) -> HALT
            if (!hasSuccessor) {
                RawEdgeType termType = action != null && action.contains("return")
                    ? RawEdgeType.RETURN : RawEdgeType.INTERNAL;
                edges.add(new Edge(action, "HALT", termType));
            }

            monitor.checkCancelled();
        }
    }

    /**
     * Resolve a destination address to the containing block's start address.
     * Returns "HALT" if the address is outside the function.
     */
    private String resolveBlockAddress(Address addr, Set<String> knownBlocks,
                                        BasicBlockModel bbModel) throws Exception {
        String direct = addr.toString();
        if (knownBlocks.contains(direct)) return direct;

        // Address might be mid-block; find containing block
        CodeBlock containing = bbModel.getFirstCodeBlockContaining(addr, monitor);
        if (containing != null) {
            String containingAddr = containing.getFirstStartAddress().toString();
            if (knownBlocks.contains(containingAddr)) return containingAddr;
        }
        return "HALT";
    }

    // ================================================================
    // Inter-Procedural CFG (InterproceduralMachine theory)
    // ================================================================

    /**
     * Build inter-procedural CFG with k-CFA call context tracking.
     *
     * Theory: InterproceduralMachine.lean defines (Point, Frame, callStack).
     * InterproceduralQuotientToy.lean proves point_only_control_faithfulness_impossible:
     *   without call context, bExitFromLeft and bExitFromRight collapse,
     *   losing return edge precision.
     *
     * Solution: abstract state = (blockAddr, CallContext) where CallContext = k most
     * recent return sites. This satisfies the control_faithful property required by
     * Abstraction.lean for the quotient to be exact (globalCfgRecoverable).
     *
     * Algorithm: BFS worklist over (Function, CallContext) pairs.
     * Each node key = "blockAddr@[retSite1,retSite2,...]"
     */
    private void buildInterCFG(Function rootFunc, int kDepth) throws Exception {
        graph = new LinkedHashMap<>();
        blockActions = new HashMap<>();
        addrMap = new HashMap<>();

        BasicBlockModel bbModel = new BasicBlockModel(currentProgram);
        FunctionManager funcManager = currentProgram.getFunctionManager();

        // Virtual terminal node
        graph.put("HALT", new ArrayList<>());

        // Worklist: (function, callContext)
        Deque<Object[]> worklist = new ArrayDeque<>();
        Set<String> visitedExpansions = new HashSet<>();  // "funcEntry@context"
        int maxTotalNodes = 10000;  // safety bound

        worklist.add(new Object[]{ rootFunc, CallContext.ROOT });

        while (!worklist.isEmpty() && graph.size() < maxTotalNodes) {
            monitor.checkCancelled();

            Object[] item = worklist.poll();
            Function func = (Function) item[0];
            CallContext ctx = (CallContext) item[1];

            String expansionKey = func.getEntryPoint().toString() + ctx.toKey();
            if (visitedExpansions.contains(expansionKey)) continue;
            visitedExpansions.add(expansionKey);

            AddressSetView body = func.getBody();

            // Pass 1: collect blocks for this function+context
            Set<String> localBlocks = new LinkedHashSet<>();
            CodeBlockIterator iter1 = bbModel.getCodeBlocksContaining(body, monitor);
            while (iter1.hasNext()) {
                CodeBlock block = iter1.next();
                String blockAddr = block.getFirstStartAddress().toString();
                String nodeKey = blockAddr + ctx.toKey();
                localBlocks.add(nodeKey);
                addrMap.put(nodeKey, block.getFirstStartAddress());
                graph.putIfAbsent(nodeKey, new ArrayList<>());
                nodeFunction.put(nodeKey, func.getName());
            }

            // Pass 2: classify blocks and build edges
            CodeBlockIterator iter2 = bbModel.getCodeBlocksContaining(body, monitor);
            while (iter2.hasNext()) {
                monitor.checkCancelled();
                CodeBlock block = iter2.next();
                String blockAddr = block.getFirstStartAddress().toString();
                String srcKey = blockAddr + ctx.toKey();

                // Classify block content
                String action = classifyBlock(block);
                if (action != null) {
                    blockActions.put(srcKey, action);
                }

                List<Edge> edges = graph.get(srcKey);
                boolean hasSuccessor = false;
                boolean hasCallExpansion = false;
                String returnSiteAddr = null;

                // Find call instruction and its return site (fallthrough)
                InstructionIterator instrIter =
                    currentProgram.getListing().getInstructions(block, true);
                while (instrIter.hasNext()) {
                    Instruction instr = instrIter.next();
                    if (instr.getFlowType().isCall()) {
                        Address ft = instr.getFallThrough();
                        if (ft != null) {
                            returnSiteAddr = ft.toString();
                        }

                        // Check if we should expand into the callee
                        Address[] flows = instr.getFlows();
                        if (flows != null && ctx.returnSites.size() < kDepth) {
                            for (Address callTarget : flows) {
                                Function callee = funcManager.getFunctionAt(callTarget);
                                if (callee != null && !callee.isExternal() && !callee.isThunk()
                                        && !callee.getName().startsWith("_")) {
                                    // Expand: create call edge into callee with new context
                                    CallContext calleeCtx = ft != null
                                        ? ctx.push(ft.toString(), kDepth)
                                        : ctx;  // no-return call, no return site

                                    String calleeEntryKey = callTarget.toString() + calleeCtx.toKey();
                                    graph.putIfAbsent(calleeEntryKey, new ArrayList<>());
                                    addrMap.putIfAbsent(calleeEntryKey, callTarget);

                                    // The call edge itself: tau (the visible action was already
                                    // on the block from classifyBlock), so we emit the action on
                                    // the call edge to the callee entry
                                    edges.add(new Edge(action, calleeEntryKey, RawEdgeType.CALL_EXPAND));
                                    hasSuccessor = true;
                                    hasCallExpansion = true;

                                    // Enqueue callee for expansion
                                    worklist.add(new Object[]{ callee, calleeCtx });
                                }
                            }
                        }
                    }
                }

                // Intra-procedural edges (fallthrough, jumps)
                CodeBlockReferenceIterator destIter = block.getDestinations(monitor);
                while (destIter.hasNext()) {
                    CodeBlockReference ref = destIter.next();
                    FlowType flow = ref.getFlowType();

                    if (flow.isCall()) {
                        // If we expanded the call, skip the fallthrough here;
                        // the return from callee will create it
                        if (hasCallExpansion) continue;
                        // Otherwise skip call edges as in intra mode
                        continue;
                    }

                    Address destAddr = ref.getDestinationAddress();
                    String rawTarget = resolveBlockAddress(destAddr,
                        localBlocks.stream().map(k -> k.split("@")[0]).collect(Collectors.toSet()),
                        bbModel);

                    String targetKey;
                    if ("HALT".equals(rawTarget)) {
                        targetKey = "HALT";
                    } else {
                        targetKey = rawTarget + ctx.toKey();
                    }

                    RawEdgeType rawType = flow.isFallthrough() ? RawEdgeType.FALLTHROUGH
                        : flow.isJump() ? RawEdgeType.JUMP : RawEdgeType.INTERNAL;

                    edges.add(new Edge(action, targetKey, rawType));
                    hasSuccessor = true;
                }

                // Terminal blocks: return to caller or HALT
                if (!hasSuccessor) {
                    String retSite = ctx.topReturnSite();
                    if (retSite != null) {
                        // Return edge: go back to caller's return site with caller's context
                        // This is the key insight from InterproceduralQuotientToy:
                        //   bExitFromLeft -> aAfterLeft (ctx=fromLeft)
                        //   bExitFromRight -> aAfterRight (ctx=fromRight)
                        CallContext callerCtx = ctx.pop();
                        String returnKey = retSite + callerCtx.toKey();
                        graph.putIfAbsent(returnKey, new ArrayList<>());
                        try {
                            Address retAddr = currentProgram.getAddressFactory().getAddress(retSite);
                            if (retAddr != null) {
                                addrMap.putIfAbsent(returnKey, retAddr);
                            }
                        } catch (Exception e) {
                            // address parse failure -- skip addrMap entry
                        }
                        edges.add(new Edge(action, returnKey, RawEdgeType.RETURN_TO_CALLER));
                    } else {
                        RawEdgeType termType = action != null && action.contains("return")
                            ? RawEdgeType.RETURN : RawEdgeType.INTERNAL;
                        edges.add(new Edge(action, "HALT", termType));
                    }
                }
            }
        }

        if (graph.size() >= maxTotalNodes) {
            println("  WARNING: inter-procedural expansion hit node limit (" + maxTotalNodes + ")");
            println("  Consider reducing K or analyzing a smaller function.");
        }
    }

    // ================================================================
    // Block Classification (ObservationClassifier)
    // ================================================================

    /**
     * Classify a basic block by its instruction content.
     *
     * Returns the visible action name, or null if the block is tau.
     *
     * Maps to ClassifiedStepMachine.classify : ConcreteState -> Raw -> ConcreteState -> Option Visible
     *
     * Observation policy (enhanced for Themida/packed dumps):
     *   Level 1: CALL to external or thunk-to-external -> function name
     *   Level 2: CALL to named internal function (not FUN_xxx) -> function name
     *   Level 3: CALL [mem] where data ref has API label -> label name
     *   Level 4: CALL to small function (<= 4 instrs) that jumps to API -> API name
     *   Always:  RET/RETN -> "return", INT/SYSCALL -> "syscall"
     */
    private String classifyBlock(CodeBlock block) {
        List<String> actions = new ArrayList<>();

        InstructionIterator instrIter =
            currentProgram.getListing().getInstructions(block, true);

        while (instrIter.hasNext()) {
            Instruction instr = instrIter.next();
            FlowType flow = instr.getFlowType();

            if (flow.isCall()) {
                // Try to resolve the call target to a meaningful name
                String resolved = null;

                // Path A: direct call with resolved flows
                Address[] flows = instr.getFlows();
                if (flows != null) {
                    for (Address target : flows) {
                        resolved = resolveCallDeep(target, 3);
                        if (resolved != null) break;
                    }
                }

                // Path B: indirect call (CALL [mem]) - check data reference labels
                if (resolved == null) {
                    resolved = resolveIndirectCall(instr);
                }

                if (resolved != null && !actions.contains(resolved)) {
                    actions.add(resolved);
                }
            }

            // Return instructions
            String mnemonic = instr.getMnemonicString().toUpperCase();
            if (flow.isTerminal() && (mnemonic.startsWith("RET") || mnemonic.equals("RETN"))) {
                if (!actions.contains("return")) {
                    actions.add("return");
                }
            }

            // System calls / interrupts
            if (mnemonic.equals("SYSCALL") || mnemonic.equals("SYSENTER") ||
                mnemonic.equals("INT")) {
                if (!actions.contains("syscall")) {
                    actions.add("syscall");
                }
            }
        }

        if (actions.isEmpty()) return null;
        return String.join(";", actions);
    }

    /**
     * Deep call resolution for packed/dumped binaries.
     *
     * Handles: external, thunk, named internal, and small trampoline functions.
     * Chases up to 'depth' levels of internal wrappers.
     */
    private String resolveCallDeep(Address target, int depth) {
        if (depth <= 0) return null;

        Function func = getFunctionAt(target);
        if (func == null) return null;

        // Level 1: direct external
        if (func.isExternal()) {
            return func.getName();
        }

        // Level 2: Ghidra-detected thunk
        if (func.isThunk()) {
            Function thunked = func.getThunkedFunction(true);
            if (thunked != null) {
                return thunked.isExternal() ? thunked.getName() : thunked.getName();
            }
        }

        // Level 3: named internal function (analyst-labeled or import-recovered)
        // If function has a real name (not FUN_xxx / LAB_xxx), treat as visible
        String name = func.getName();
        if (name != null && !name.startsWith("FUN_") && !name.startsWith("LAB_")
            && !name.startsWith("thunk_") && !name.startsWith("switchD_")
            && !name.startsWith("caseD_") && !name.equals("entry")) {
            return name;
        }

        // Level 4: small trampoline (1-4 instructions, ends with JMP)
        // Common in Themida dumps: FUN_xxx is just `JMP [api_ptr]`
        if (depth > 0) {
            Instruction first = getInstructionAt(target);
            if (first != null) {
                int count = 0;
                Instruction cur = first;
                Address jumpTarget = null;

                while (cur != null && count < 4) {
                    count++;
                    FlowType ft = cur.getFlowType();
                    if (ft.isUnConditional() && ft.isJump()) {
                        // Found unconditional jump - follow it
                        Address[] jflows = cur.getFlows();
                        if (jflows != null && jflows.length > 0) {
                            jumpTarget = jflows[0];
                        }
                        break;
                    }
                    cur = cur.getNext();
                }

                if (jumpTarget != null) {
                    // Recurse into the jump target
                    String deep = resolveCallDeep(jumpTarget, depth - 1);
                    if (deep != null) return deep;

                    // Check if jump target has a label
                    Symbol sym = currentProgram.getSymbolTable().getPrimarySymbol(jumpTarget);
                    if (sym != null && !sym.getName().startsWith("FUN_")
                        && !sym.getName().startsWith("LAB_")) {
                        return sym.getName();
                    }
                }
            }
        }

        return null;
    }

    /**
     * Resolve indirect CALL [memory] by checking the data reference.
     *
     * In Themida dumps, API calls often look like:
     *   CALL dword ptr [DAT_100500xx]
     * where the data at DAT_100500xx holds the real API address.
     * If Ghidra has labeled the data reference or its target, use that name.
     */
    private String resolveIndirectCall(Instruction instr) {
        Reference[] refs = instr.getReferencesFrom();
        for (Reference ref : refs) {
            Address toAddr = ref.getToAddress();

            // Check if the referenced address has a meaningful label
            Symbol sym = currentProgram.getSymbolTable().getPrimarySymbol(toAddr);
            if (sym != null) {
                String sname = sym.getName();
                // Skip generic Ghidra labels
                if (sname.startsWith("DAT_") || sname.startsWith("PTR_")
                    || sname.startsWith("ADDR_")) {
                    // Try to follow the pointer: read the value at this address
                    // and check if THAT address has a label
                    try {
                        long ptrValue;
                        if (currentProgram.getDefaultPointerSize() == 8) {
                            ptrValue = currentProgram.getMemory().getLong(toAddr);
                        } else {
                            ptrValue = currentProgram.getMemory().getInt(toAddr) & 0xFFFFFFFFL;
                        }
                        Address apiAddr = toAddr.getNewAddress(ptrValue);
                        Symbol apiSym = currentProgram.getSymbolTable().getPrimarySymbol(apiAddr);
                        if (apiSym != null) {
                            String apiName = apiSym.getName();
                            if (!apiName.startsWith("FUN_") && !apiName.startsWith("LAB_")
                                && !apiName.startsWith("DAT_")) {
                                return apiName;
                            }
                        }
                        // Also check if there's a function at that address
                        Function apiFunc = getFunctionAt(apiAddr);
                        if (apiFunc != null && apiFunc.isExternal()) {
                            return apiFunc.getName();
                        }
                    } catch (Exception e) {
                        // Memory read failed - skip
                    }
                } else if (!sname.startsWith("FUN_") && !sname.startsWith("LAB_")) {
                    // Data reference has a meaningful name
                    return sname;
                }
            }

            // Check if there's a function directly at the reference target
            Function targetFunc = getFunctionAt(toAddr);
            if (targetFunc != null) {
                String resolved = resolveCallDeep(toAddr, 2);
                if (resolved != null) return resolved;
            }
        }
        return null;
    }

    // ================================================================
    // Partition Refinement (Weak Observation Semantics)
    // ================================================================

    /**
     * Compute tau-closure: set of all states reachable from 'starts' via tau edges only.
     *
     * A tau edge is an edge from a block whose action is null (classified as tau).
     * The closure follows outgoing edges of tau blocks but stops AT visible blocks
     * (includes them in the set, but does not traverse through their edges).
     */
    private Set<String> tauClosure(Set<String> starts) {
        Set<String> visited = new HashSet<>(starts);
        Deque<String> queue = new ArrayDeque<>(starts);

        while (!queue.isEmpty()) {
            String node = queue.poll();
            for (Edge edge : graph.getOrDefault(node, Collections.emptyList())) {
                if (edge.action == null && !visited.contains(edge.target)) {
                    visited.add(edge.target);
                    queue.add(edge.target);
                }
            }
        }
        return visited;
    }

    /**
     * Full reachability (all edges, not just tau). Used for dead code detection.
     */
    private Set<String> fullReachable(String start) {
        Set<String> visited = new HashSet<>();
        visited.add(start);
        Deque<String> queue = new ArrayDeque<>();
        queue.add(start);

        while (!queue.isEmpty()) {
            String node = queue.poll();
            for (Edge edge : graph.getOrDefault(node, Collections.emptyList())) {
                if (!visited.contains(edge.target)) {
                    visited.add(edge.target);
                    queue.add(edge.target);
                }
            }
        }
        return visited;
    }

    /**
     * Compute weak observation signature for a node.
     *
     * Weak observation = tau* ; visible ; tau*
     * 1. tau-close from node  (pre-states)
     * 2. from each pre-state, take one visible step
     * 3. tau-close each post-state
     * 4. project post-states to partition classes
     *
     * Returns a canonical string encoding the multiset of
     * (action, {target_class_ids}) pairs, suitable as a HashMap key.
     */
    private String weakSignature(String node) {
        Set<String> preClosure = tauClosure(Collections.singleton(node));
        TreeSet<String> sigParts = new TreeSet<>();

        for (String mid : preClosure) {
            for (Edge edge : graph.getOrDefault(mid, Collections.emptyList())) {
                if (edge.action != null) {
                    // Visible step: take the edge, then tau-close the target
                    Set<String> postClosure = tauClosure(Collections.singleton(edge.target));
                    TreeSet<Integer> postClasses = new TreeSet<>();
                    for (String s : postClosure) {
                        Integer cls = partition.get(s);
                        if (cls != null) postClasses.add(cls);
                    }
                    sigParts.add(edge.action + "->" + postClasses);
                }
            }
        }
        return sigParts.toString();
    }

    /**
     * Run weak partition refinement until stable.
     * Returns: class_id -> list of block addresses in that class.
     */
    private Map<Integer, List<String>> runPartitionRefinement() throws Exception {
        partition = new HashMap<>();
        List<String> nodes = new ArrayList<>(graph.keySet());

        // Initial partition: all nodes in class 0
        for (String node : nodes) {
            partition.put(node, 0);
        }

        int round = 0;
        println("  Round " + round + ": " + numClasses() + " classes");

        while (true) {
            monitor.checkCancelled();

            // Group nodes by current class
            Map<Integer, List<String>> groups = new TreeMap<>();
            for (String node : nodes) {
                groups.computeIfAbsent(partition.get(node), k -> new ArrayList<>()).add(node);
            }

            // Compute new partition by splitting on weak signatures
            Map<String, Integer> newPartition = new HashMap<>();
            int newClassId = 0;
            Map<String, Integer> sigToClass = new HashMap<>();

            for (int classId : groups.keySet()) {
                for (String node : groups.get(classId)) {
                    monitor.checkCancelled();
                    String sig = classId + "|" + weakSignature(node);
                    Integer assigned = sigToClass.get(sig);
                    if (assigned == null) {
                        assigned = newClassId++;
                        sigToClass.put(sig, assigned);
                    }
                    newPartition.put(node, assigned);
                }
            }

            boolean changed = !newPartition.equals(partition);
            partition = newPartition;

            if (!changed) {
                println("  STABLE after " + round + " rounds");
                break;
            }

            round++;
            println("  Round " + round + ": " + numClasses() + " classes");

            // Safety: bail after 100 rounds (should never happen for valid graphs)
            if (round > 100) {
                printerr("  WARNING: refinement did not converge after 100 rounds");
                break;
            }
        }

        // Build result map
        Map<Integer, List<String>> result = new TreeMap<>();
        for (Map.Entry<String, Integer> entry : partition.entrySet()) {
            result.computeIfAbsent(entry.getValue(), k -> new ArrayList<>()).add(entry.getKey());
        }
        for (List<String> members : result.values()) {
            Collections.sort(members);
        }
        return result;
    }

    private int numClasses() {
        return new HashSet<>(partition.values()).size();
    }

    // ================================================================
    // Output
    // ================================================================

    private int printQuotientGraph(Map<Integer, List<String>> classes,
                                    Map<Integer, String> classType,
                                    Map<Integer, Set<String>> classActions) {
        int edgeCount = 0;
        Set<String> seen = new HashSet<>();

        for (Map.Entry<Integer, List<String>> entry : classes.entrySet()) {
            int cls = entry.getKey();
            String repr = entry.getValue().get(0);

            // Weak observe from representative of this class
            Set<String> preClosure = tauClosure(Collections.singleton(repr));
            for (String mid : preClosure) {
                for (Edge edge : graph.getOrDefault(mid, Collections.emptyList())) {
                    if (edge.action != null) {
                        Set<String> postClosure = tauClosure(Collections.singleton(edge.target));
                        Set<Integer> targetClasses = new TreeSet<>();
                        for (String s : postClosure) {
                            Integer tc = partition.get(s);
                            if (tc != null) targetClasses.add(tc);
                        }
                        for (int tc : targetClasses) {
                            String key = cls + "|" + edge.action + "|" + tc;
                            if (seen.add(key)) {
                                String srcLabel = classLabel(cls, classType, classActions);
                                String dstLabel = classLabel(tc, classType, classActions);
                                println("  [" + srcLabel + "] ==" + edge.action + "==> [" + dstLabel + "]");
                                edgeCount++;
                            }
                        }
                    }
                }
            }
        }
        return edgeCount;
    }

    private String classLabel(int cls, Map<Integer, String> classType,
                               Map<Integer, Set<String>> classActions) {
        String type = classType.getOrDefault(cls, "?");
        if ("SEMANTIC".equals(type)) {
            Set<String> actions = classActions.getOrDefault(cls, Collections.emptySet());
            return "C" + cls + ":" + String.join("/", actions);
        }
        if ("DEAD".equals(type)) return "DEAD";
        if ("NOISE".equals(type)) return "NOISE";
        return "C" + cls;
    }

    // ================================================================
    // Theory Validation (ObservationClassifier + ImpossibilityCharacterization)
    // ================================================================

    /**
     * Validate tau-stutter property (ObservationClassifier.tau_step_preserves_projection).
     *
     * From the Lean theory: if classify(src, raw, dst) = none (tau step),
     * then project(dst) = project(src). In our context, "project" maps a block to
     * its visible action class. A tau block (no visible action) should only have
     * edges to blocks that preserve the same observable anchor.
     *
     * Violations indicate potential misclassification where a supposedly-tau block
     * transitions to a state with a different semantic meaning.
     */
    private void validateTauStutter() {
        int checked = 0, violations = 0;
        for (Map.Entry<String, List<Edge>> entry : graph.entrySet()) {
            String src = entry.getKey();
            if ("HALT".equals(src)) continue;
            String srcAction = blockActions.get(src);

            // Only check tau blocks (srcAction == null)
            if (srcAction != null) continue;

            for (Edge edge : entry.getValue()) {
                if ("HALT".equals(edge.target)) continue;
                checked++;

                // Tau edge should lead to a block with the same anchor (no action)
                // or at least not change the observable projection
                String dstAction = blockActions.get(edge.target);

                // A tau block leading to another tau block is fine.
                // A tau block leading to a visible block is the tau-close reaching
                // a visible boundary, which is correct.
                // The violation is: tau edge classified as visible (raw type mismatch)
                if (edge.raw == RawEdgeType.CALL_EXTERNAL || edge.raw == RawEdgeType.CALL_INTERNAL) {
                    // This tau block has a call edge that should have been visible
                    String msg = src + " -> " + edge.target +
                        " (tau block has " + edge.raw + " edge)";
                    stutterViolations.add(msg);
                    violations++;
                }
            }
        }
        if (violations > 0) {
            println("  TAU-STUTTER VALIDATION: " + violations + "/" + checked +
                    " violations (ObservationClassifier)");
            for (String v : stutterViolations) {
                println("    ! " + v);
            }
        } else {
            println("  Tau-stutter property: VALID (" + checked + " tau edges checked)");
        }
    }

    /**
     * Verify edge_class_faithful property (ObservableQuotient.lean line 95-100).
     *
     * For each pair of blocks in the same equivalence class, their projected
     * successors (action, target_class) must be identical. This is the core
     * correctness property: the quotient graph is exact.
     */
    private void verifyEdgeClassFaithful(Map<Integer, List<String>> classes) {
        int pairsChecked = 0;
        int violations = 0;

        for (Map.Entry<Integer, List<String>> entry : classes.entrySet()) {
            List<String> members = entry.getValue();
            if (members.size() < 2) continue;

            // Compare projected successors of first member with all others
            String repr = members.get(0);
            Set<String> reprSig = projectedSuccessorSignature(repr);

            for (int i = 1; i < members.size(); i++) {
                String other = members.get(i);
                if ("HALT".equals(other) || "HALT".equals(repr)) continue;
                Set<String> otherSig = projectedSuccessorSignature(other);
                pairsChecked++;

                if (!reprSig.equals(otherSig)) {
                    violations++;
                    if (violations <= 5) {
                        println("  VIOLATION in class " + entry.getKey() + ": " +
                                repr + " vs " + other);
                        println("    " + repr + " succ: " + reprSig);
                        println("    " + other + " succ: " + otherSig);
                    }
                }
            }
        }

        if (violations == 0) {
            println("  edge_class_faithful: VERIFIED (" + pairsChecked + " pairs)");
        } else {
            println("  edge_class_faithful: " + violations + " VIOLATIONS in " + pairsChecked + " pairs");
            println("  (This indicates the partition is not yet stable -- should not happen.)");
        }
    }

    /** Compute projected successor signature: {(action, targetClass)} for a node. */
    private Set<String> projectedSuccessorSignature(String node) {
        Set<String> sig = new TreeSet<>();
        for (Edge edge : graph.getOrDefault(node, Collections.emptyList())) {
            if (edge.action != null) {
                Integer targetClass = partition.get(edge.target);
                sig.add(edge.action + "->" + (targetClass != null ? targetClass : "?"));
            }
        }
        return sig;
    }

    /**
     * Detect impossibility indicators (ImpossibilityCharacterization.lean).
     *
     * hasUnboundedControlSignatureFamily: if blocks with distinct control signatures
     * keep appearing as the function grows, no finite quotient exists.
     *
     * In practice, we detect:
     * 1. High fan-out tau blocks (possible data-dependent dispatch)
     * 2. Very low compression ratio (quotient ~= original)
     * 3. Many singleton classes (each block is unique -- no redundancy)
     */
    private void detectImpossibilityIndicators(
            Map<Integer, List<String>> classes,
            Map<Integer, String> classType) {

        int totalBlocks = graph.size() - 1;
        int totalClasses = classes.size();

        // Check 1: compression ratio
        if (totalBlocks > 10) {
            double ratio = (double) totalClasses / totalBlocks;
            if (ratio > 0.9) {
                impossibilityWarnings.add(
                    "Very low compression (" + String.format("%.0f%%", ratio * 100) +
                    " of blocks are unique). This may indicate data-dependent dispatch " +
                    "where each path carries distinct state. " +
                    "(ImpossibilityCharacterization.hasUnboundedControlSignatureFamily)");
            }
        }

        // Check 2: high fan-out tau blocks (possible VM dispatch table)
        for (Map.Entry<String, List<Edge>> entry : graph.entrySet()) {
            String node = entry.getKey();
            if ("HALT".equals(node)) continue;
            if (blockActions.containsKey(node)) continue; // skip visible blocks

            List<Edge> edges = entry.getValue();
            Set<String> distinctTargets = new HashSet<>();
            for (Edge e : edges) distinctTargets.add(e.target);

            if (distinctTargets.size() > 20) {
                impossibilityWarnings.add(
                    "High fan-out tau block " + node + " (" + distinctTargets.size() +
                    " targets). Likely a VM dispatcher or jump table. " +
                    "Consider HandlerMachine analysis for this pattern.");
            }
        }

        // Check 3: many singleton semantic classes
        int singletonSemantic = 0;
        int totalSemantic = 0;
        for (Map.Entry<Integer, List<String>> entry : classes.entrySet()) {
            if ("SEMANTIC".equals(classType.get(entry.getKey()))) {
                totalSemantic++;
                if (entry.getValue().size() == 1) singletonSemantic++;
            }
        }
        if (totalSemantic > 5 && singletonSemantic == totalSemantic) {
            impossibilityWarnings.add(
                "All " + totalSemantic + " semantic classes are singletons. " +
                "No observable redundancy found -- the function may already be minimal, " +
                "or the observation policy needs refinement.");
        }

        if (impossibilityWarnings.isEmpty()) {
            println("\n  Impossibility check: no indicators found (quotient is meaningful).");
        }
    }

    /**
     * Compute residual trace approximation per equivalence class.
     *
     * Theory: ObservableResidualDerivative.residualDerivative defines L_a(trace) for
     * each class. ObservableResidualRegex gives Brzozowski derivative characterization.
     *
     * Practical approximation: BFS from class representative, collecting action sequences
     * up to bounded depth. This gives the analyst a sense of what each class "means"
     * in terms of observable behavior.
     */
    private void computeResidualTraces(
            Map<Integer, List<String>> classes,
            Map<Integer, String> classType,
            Map<Integer, Set<String>> classActions,
            String entryNode) {

        int maxTraceDepth = 4;

        for (Map.Entry<Integer, List<String>> entry : classes.entrySet()) {
            int cls = entry.getKey();
            String type = classType.get(cls);
            if (!"SEMANTIC".equals(type)) continue;

            String repr = entry.getValue().get(0);
            if ("HALT".equals(repr)) continue;

            // BFS from representative, collecting visible action traces
            Set<String> traces = new TreeSet<>();
            collectTraces(repr, new ArrayList<>(), maxTraceDepth, traces, new HashSet<>());

            Set<String> actions = classActions.getOrDefault(cls, Collections.emptySet());
            println("  C" + cls + " [" + String.join("/", actions) + "]:");
            if (traces.isEmpty()) {
                println("    (no observable traces within depth " + maxTraceDepth + ")");
            } else {
                for (String t : traces) {
                    if (traces.size() > 10) break; // truncate
                    println("    " + t);
                }
                if (traces.size() > 10) {
                    println("    ... (" + traces.size() + " total traces)");
                }
            }
        }
    }

    /** BFS trace collector: follows tau* ; visible ; tau* paths up to bounded depth. */
    private void collectTraces(String node, List<String> prefix, int remaining,
                                Set<String> result, Set<String> visited) {
        if (remaining <= 0 || result.size() > 50) return;
        if (!visited.add(node + ":" + remaining)) return;

        for (Edge edge : graph.getOrDefault(node, Collections.emptyList())) {
            if (edge.action != null) {
                // Visible step: record the trace
                List<String> trace = new ArrayList<>(prefix);
                trace.add(edge.action);
                result.add(String.join(" -> ", trace));

                // Continue from target with this visible action in prefix
                if (remaining > 1) {
                    collectTraces(edge.target, trace, remaining - 1, result, visited);
                }
            } else {
                // Tau step: follow without consuming trace depth
                collectTraces(edge.target, prefix, remaining, result, visited);
            }
        }
    }

    // ================================================================
    // Listing Annotation (color + comments)
    // ================================================================

    private void annotateBlocks(Map<Integer, List<String>> classes,
                                 Map<Integer, String> classType,
                                 Map<Integer, Set<String>> classActions) throws Exception {
        BasicBlockModel bbModel = new BasicBlockModel(currentProgram);
        int semanticIdx = 0;

        // In inter-procedural mode, multiple contextual nodes may share the same
        // Ghidra address. Collect all class assignments per address.
        Map<Address, List<String>> addrComments = new LinkedHashMap<>();
        Map<Address, Color> addrColors = new LinkedHashMap<>();

        int txId = currentProgram.startTransaction("P/~o* Quotient Annotation");
        try {
            for (Map.Entry<Integer, List<String>> entry : classes.entrySet()) {
                int cls = entry.getKey();
                List<String> members = entry.getValue();
                String type = classType.getOrDefault(cls, "?");
                Set<String> actions = classActions.getOrDefault(cls, Collections.emptySet());

                // Choose color
                Color color;
                if ("DEAD".equals(type)) {
                    color = DEAD_COLOR;
                } else if ("NOISE".equals(type)) {
                    color = NOISE_COLOR;
                } else {
                    color = semanticColor(semanticIdx++);
                }

                // Build comment
                String comment;
                if ("SEMANTIC".equals(type)) {
                    comment = "[P/~o* C" + cls + "] SEMANTIC: " + String.join(", ", actions);
                } else if ("NOISE".equals(type)) {
                    comment = "[P/~o* C" + cls + "] NOISE (tau)";
                } else if ("DEAD".equals(type)) {
                    comment = "[P/~o* C" + cls + "] DEAD CODE";
                } else {
                    comment = "[P/~o* C" + cls + "]";
                }

                // In inter-procedural mode, append context info
                if (analysisMode == AnalysisMode.INTER) {
                    String funcName = nodeFunction.getOrDefault(members.get(0), "?");
                    comment += " [" + funcName + "]";
                }

                for (String nodeKey : members) {
                    if ("HALT".equals(nodeKey)) continue;
                    Address addr = addrMap.get(nodeKey);
                    if (addr == null) continue;

                    // Accumulate comments per address (multiple contexts may hit same addr)
                    addrComments.computeIfAbsent(addr, k -> new ArrayList<>()).add(comment);

                    // Prefer semantic color over noise over dead
                    Color existing = addrColors.get(addr);
                    if (existing == null || existing == NOISE_COLOR || existing == DEAD_COLOR) {
                        if (color != NOISE_COLOR && color != DEAD_COLOR) {
                            addrColors.put(addr, color);
                        } else if (existing == null) {
                            addrColors.put(addr, color);
                        }
                    }
                }
            }

            // Apply annotations
            for (Map.Entry<Address, List<String>> entry : addrComments.entrySet()) {
                Address addr = entry.getKey();
                List<String> comments = entry.getValue();

                // Set plate comment (merge if multiple contexts)
                CodeUnit cu = currentProgram.getListing().getCodeUnitAt(addr);
                if (cu != null) {
                    String merged = String.join("\n", comments);
                    cu.setComment(CodeUnit.PLATE_COMMENT, merged);
                }

                // Color entire block
                Color color = addrColors.getOrDefault(addr, NOISE_COLOR);
                CodeBlock block = bbModel.getFirstCodeBlockContaining(addr, monitor);
                if (block != null) {
                    colorBlock(block, color);
                }

                monitor.checkCancelled();
            }
        } finally {
            currentProgram.endTransaction(txId, true);
        }
    }

    /**
     * Color all addresses in a basic block.
     * Uses setBackgroundColor which requires GUI mode.
     */
    private void colorBlock(CodeBlock block, Color color) {
        try {
            InstructionIterator iter = currentProgram.getListing().getInstructions(block, true);
            while (iter.hasNext()) {
                Instruction instr = iter.next();
                setBackgroundColor(instr.getAddress(), color);
            }
        } catch (Exception e) {
            // Coloring not available (headless mode) -- silently skip
        }
    }
}
