"""Validate compiled imports before projecting them onto the subject diagram."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import sys

from roots import DIRECTORIES, ROOT, SUBJECTS, subject

# Same-branch imports and pure prerequisites are always allowed.
CORE = {"Algebraic", "IntegerSearch", "Memory", "Program", "RAM", "Rational"}
BRANCH_DEPS = {
    "Core": set(),
    "Record": {"Core"},
    "Storage": {"Core", "Record"},
    "Random": {"Core"},
    "Bits": {"Core"},
    "Parameters": {"Core", "Record", "Storage", "Random"},
}


def owner(module):
    if module == "Theory":
        return "Theory"
    root = subject(module)
    if root == "Computation" and module != root:
        family = module.split(".")[1]
        if family in CORE:
            return "Core"
        if family in BRANCH_DEPS and family != "Core":
            return family
        raise ValueError(f"Unknown Computation family in {module}")
    if root is None:
        raise ValueError(f"Unowned module {module}")
    return root


def check_boundaries(graph):
    """Checking every direct edge also prevents indirect imports of higher layers."""
    owners = {module: owner(module) for module in graph}
    for module, deps in graph.items():
        src = owners[module]
        for dep in deps:
            if dep not in owners:
                if dep.partition(".")[0] in (*DIRECTORIES, "Theory"):
                    raise ValueError(f"Missing module {dep} imported by {module}")
                continue  # Mathlib, Frontier and other external libraries
            dst = owners[dep]
            if module == "Theory":
                allowed = dep == "Foundations" or dep.endswith(".Theory")
            elif dep in SUBJECTS or dep == "Theory":
                allowed = False
            elif dep == "Computation.Record" and module != "Computation":
                allowed = False
            elif dst == "Foundations":
                allowed = True
            elif src == "Foundations":
                allowed = False
            elif src == "Computation":
                allowed = dst in BRANCH_DEPS
            elif src in BRANCH_DEPS:
                allowed = dst == src or dst in BRANCH_DEPS[src]
            else:
                allowed = not (src.startswith("Algorithms.") and dst.startswith("Applications."))
            if not allowed:
                raise ValueError(f"Forbidden import {module} ({src}) → {dep} ({dst})")


def render(lines):
    graph = {}
    for line in lines:
        if line.startswith("M\t"):
            _, module, imports = line.rstrip("\n").split("\t")
            graph[module] = imports.split()
    check_boundaries(graph)
    counts = Counter()
    edges = defaultdict(set)
    for module, imports in graph.items():
        src = subject(module)
        if src is None:  # Theory is the cross-subject pure entry point.
            continue
        counts[src] += 1
        for dep in imports:
            dst = subject(dep)
            if dst and dst != src:
                edges[src].add(dst)
    if not set(SUBJECTS).issubset(graph):
        raise ValueError("Expected the full production catalog. See docs/NAVIGATION.md")

    yield "# Subject dependencies\n"
    yield ("Arrows point from prerequisites to users. The diagram omits edges implied\n"
           "by longer paths. The table includes every direct dependency and counts\n"
           "each subject root.\n")
    yield "```mermaid"
    yield "flowchart LR"
    closure = {}
    for src in SUBJECTS:
        if not edges[src] <= closure.keys():
            raise ValueError(f"Check the dependency order for {src}")
        indirect = set().union(*(closure[dst] for dst in edges[src]))
        closure[src] = edges[src] | indirect
        for dst in sorted(edges[src] - indirect):
            yield f"    {dst.split('.')[-1]} --> {src.split('.')[-1]}"
    yield "```\n"
    yield "| Subject guide | Modules | Direct prerequisites |"
    yield "|---|---:|---|"
    for name in SUBJECTS:
        deps = ", ".join(s for s in SUBJECTS if s in edges[name]) or "None"
        path = Path(*name.split(".")).as_posix()
        yield f"| [{name}](../{path}/README.md) | {counts[name]} | {deps} |"
    yield "\n[Independent mathematics](THEORY.md) · [Interfaces](DEPENDENCIES.md) · [Regenerate this page](NAVIGATION.md#regeneration)"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = ROOT / "docs/IMPORTS.md"
    page = "\n".join(render(sys.stdin)) + "\n"
    if args.check:
        if not path.exists() or page != path.read_text():
            raise SystemExit("Outdated docs/IMPORTS.md. See docs/NAVIGATION.md")
    else:
        path.write_text(page)
