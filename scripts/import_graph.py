"""Build the subject map from the project imports in Lean's compiled catalog."""
from collections import Counter, defaultdict
import argparse
import sys

from roots import ROOT, SUBJECTS


def subject(module):
    prefix, _, name = module.partition(".")
    return name.split(".")[0] if prefix == "Algorithms" else prefix


def render(lines):
    counts = Counter()
    edges = defaultdict(set)
    for line in lines:
        if not line.startswith("M\t"):
            continue
        _, module, imports = line.rstrip("\n").split("\t")
        src = subject(module)
        if src not in SUBJECTS:
            continue
        counts[src] += 1
        for dep in imports.split():
            dst = subject(dep)
            if dst in SUBJECTS and dst != src:
                edges[src].add(dst)
    if set(counts) != set(SUBJECTS):
        raise ValueError("Expected the full production catalog. See docs/NAVIGATION.md")

    yield "# Subject dependencies\n"
    yield "An arrow points from a prerequisite to its user. The diagram omits edges"
    yield "already implied by a longer path. The table lists every direct dependency"
    yield "and counts modules including each subject root.\n"
    yield "```mermaid"
    yield "flowchart LR"
    # The audit requires the subjects to be in dependency order.
    closure = {}
    for src in SUBJECTS:
        if not edges[src] <= closure.keys():
            raise ValueError(f"Check the dependency order for {src}")
        indirect = set().union(*(closure[dst] for dst in edges[src]))
        closure[src] = edges[src] | indirect
        for dst in sorted(edges[src] - indirect):
            yield f"    {dst} --> {src}"
    yield "```\n"
    yield "| Subject guide | Modules | Direct prerequisites |"
    yield "|---|---:|---|"
    for name in SUBJECTS:
        deps = ", ".join(s for s in SUBJECTS if s in edges[name]) or "None"
        yield f"| [{name}](../Algorithms/{name}/README.md) | {counts[name]} | {deps} |"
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
