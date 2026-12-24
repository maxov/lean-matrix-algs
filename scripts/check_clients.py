"""Check compiled clients of the verification library, including proofs and private helpers."""
from collections import defaultdict

# An example must actually use the indicated public result. The example
# may refer to mathematical definitions and the public result types.
NETWORK = "GraphAlgorithms.Congestion.Network."
SOLVE = "MatrixAlgorithms.Solver.correction"
REQUIRED = {
    "Examples.Alternating": {SOLVE},
    "Examples.Composition": {SOLVE},
    "Examples.Congestion": {NETWORK + "approximator_returns", NETWORK + "approximator_time"},
    "Examples.Queries": {NETWORK + "Queries." + name for name in ("meets", "forward_product", "transpose_product")},
    "Examples.Freivalds": {"Matrix.Freivalds.complete"},
    "Examples.Laplacian": {"Laplacian.solve", "Laplacian.LowDegree.factor_sparse"},
    "Examples.Sparse": {"Matrix.Sparse.mulVec_correct", "Matrix.Sparse.mulVec_run"},
    "Examples.SDP": {"MatrixAlgorithms.SDP.Pencil.checkGap_sound", "MatrixAlgorithms.SDP.Pencil.exactPoint_checked"},
    "Tests.Graph.MatchingRound": {NETWORK + "Traversal.RoundFrame.turn", NETWORK + "match_transfers"},
}
# The batch guarantee observes success in an online run. The Laplacian
# client chooses the source of random words. Neither needs machine proofs.
OBSERVATIONS = {
    "Examples.Congestion": {"RAMLib.Online.Flat.Exit", "RAMLib.Online.Trace", "RAMLib.Online.Trace.result"},
    "Examples.Laplacian": {
        "RAMLib.Online.Flat.Exit", "RAMLib.Online.Source.width", "RAMLib.Words.Source", "RAMLib.Words.Source.word"
    },
}


def check_examples(modules, edges, required=REQUIRED):
    used = defaultdict(set)
    for (dep, name), parts in edges.items():
        client = modules[name]
        if client not in required or client == modules[dep]:
            continue
        if "body" in parts:
            used[client].add(dep)
        impl = modules[dep]
        if (
            ".Internal." in impl
            or impl.startswith("Computation.") and dep not in OBSERVATIONS.get(client, ())
        ):
            raise ValueError(f"{client} uses {dep} from {impl} directly")
    for client, contracts in required.items():
        missing = contracts - used[client]
        if missing:
            raise ValueError(f"{client} no longer exercises {sorted(missing)}")


def consumers(modules, edges, roots):
    """Follow declarations, so importing a module alone never counts as use."""
    deps = defaultdict(list)
    for dep, name in edges:
        deps[name].append(dep)
    pending = [name for name, module in modules.items() if module.startswith(roots)]
    seen = set(pending)
    while pending:
        for dep in deps[pending.pop()]:
            if dep not in seen:
                pending.append(dep)
                seen.add(dep)
    return {modules[name] for name in seen if modules[name].startswith("Computation.")}


def owners(declarations):
    # Lean can generate the same equation in several users. Attribute
    # it to the definition, not whichever proof requested it first.
    modules = {}
    for name, data in declarations.items():
        parent, _, index = name.rpartition(".eq_")
        if index.isdigit() and parent in declarations:
            data = declarations[parent]
        modules[name] = data[0]
    return modules


def check_clients(declarations, edges):
    modules = owners(declarations)
    check_examples(modules, edges)
    production = consumers(modules, edges, ("Algorithms.", "Applications."))
    tested = consumers(modules, edges, ("Tests.", "Examples.")) - production
    # Tactics expand during elaboration. Their generated proofs cite the
    # rules they apply. The macro itself disappears from the proof term.
    library = {m for m in modules.values() if m.startswith("Computation.")} - {"Computation.Parameters.Tactic"}
    unused = library - production - tested
    if unused:
        raise ValueError(f"No compiled client for {sorted(unused)}. Check named tests and --all.")
    return len(production), sorted(tested)
