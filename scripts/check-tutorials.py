"""Run with lake env python3 scripts/check-tutorials.py after lake build."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import tomllib

from migrate_imports import migrate, read_moves

ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT / "docs/TOPICS.md"
GUIDES = [*sorted(ROOT.glob("*.md")), *sorted(ROOT.glob("*/README.md")),
          *sorted(ROOT.glob("SparsestCut/*/README.md")), *sorted(ROOT.glob("docs/*.md"))]
with (ROOT / "lakefile.toml").open("rb") as config:
    PACKAGE = tomllib.load(config)
LIBRARIES = [target["name"] for target in PACKAGE["lean_lib"]]
NAMESPACES = {
    "AlgorithmMath.Foundations": "RAMLib", "AlgorithmMath.Matrix": "MatrixAlgorithms",
    "AlgorithmMath.Graph": "GraphAlgorithms", "AlgorithmMath.Bits": "BitComplexity",
    "AlgorithmMath.Discrepancy": "MatrixDiscrepancy", "AlgorithmMath.UniformCut": "UniformCut",
    "AlgorithmMath.NonuniformCut": "SC", "MatrixKernels": "MatrixAlgorithms",
    "LinearSolvers": "MatrixAlgorithms", "Discrepancy": "MatrixDiscrepancy",
    "SparsestCut.Uniform": "UniformCut", "SparsestCut.Nonuniform": "SC",
}


def check_lean(item):
    label, source = item
    result = subprocess.run(
        ["lean", "-DautoImplicit=false", "--stdin"], input=source, text=True,
        cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if result.returncode:
        return f"{label}\n{result.stdout}"
    return None


def check_links(guide, source):
    for target in re.findall(r"\]\(([^()\s]+)\)", source):
        if "://" in target or target.startswith("mailto:"):
            continue
        path, _, anchor = target.partition("#")
        dest = (guide.parent / path).resolve() if path else guide
        if not dest.exists():
            yield f"{guide.relative_to(ROOT)} has a broken link to {target}"
        elif anchor and dest.suffix == ".md":
            headings = re.findall(r"^#+ (.*)$", dest.read_text(), re.MULTILINE)
            ids = {re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-") for h in headings}
            if anchor not in ids:
                yield f"{guide.relative_to(ROOT)} has a broken section link to {target}"


def topic_examples():
    # Derive imports from links and require the printed import to agree.
    names = defaultdict(set)
    for line in INDEX.read_text().splitlines():
        if not line.startswith("| ["):
            continue
        _, link, declarations, *_ = line.split("|")
        match = re.fullmatch(r"\[(.+?)\]\(\.\./([\w/]+)\.lean\)", link.strip())
        if not match:
            raise ValueError(f"Expected a linked Lean module in {line}")
        label, path = match.groups()
        module = path.replace("/", ".")
        lib = module.split(".")[0]
        if label != module:
            raise ValueError(f"Import label {label} disagrees with {module}")
        prefix = next((ns for base, ns in NAMESPACES.items()
                       if module == base or module.startswith(base + ".")), lib)
        symbols = re.findall(r"`([\w.]+)`", declarations)
        if not symbols:
            raise ValueError(f"Expected a declaration in {line}")
        names[module].update(f"{prefix}.{name}" for name in symbols)
    if not names:
        raise ValueError("No topic imports found")
    for module, decls in names.items():
        yield module, f"import {module}\n" + "".join(f"#check {n}\n" for n in sorted(decls))


def public_examples():
    # Use separate environments so a missing re-export cannot be supplied
    # by another library. The three compatibility imports have users too.
    examples = {
        "AlgorithmMath": ["MatrixAlgorithms.Richardson.convergence", "SC.graph_integrality_gap"],
        "RAMLib": ["RAMLib.Algebraic.Negation.opposite_work"],
        "MatrixKernels": ["MatrixAlgorithms.Operator.Plan.query_work",
                          "MatrixAlgorithms.COO.instRealEncodableInput"],
        "LinearSolvers": ["MatrixAlgorithms.Solver.solve_work"],
        "GraphAlgorithms": ["GraphAlgorithms.Cut.capacity_work"],
        "BitComplexity": ["BitComplexity.Bit.paired"],
        "Discrepancy": ["MatrixDiscrepancy.signing_operatorNorm"],
        "SparsestCut": ["UniformCut.RAM.reference", "SC.Tapes.reduction"],
        "MatrixAlgorithms": ["MatrixAlgorithms.COO.mulVec_work", "MatrixAlgorithms.Solver.solve_work"],
        "UniformCut": ["UniformCut.RAM.reference"],
        "NonuniformCut": ["SC.Tapes.reduction"],
    }
    expected = {root for lib in PACKAGE["lean_lib"] if lib["name"] != "AlgorithmTests"
                for root in lib.get("roots", [lib["name"]])}
    if examples.keys() != expected:
        raise ValueError(f"Update public examples for {examples.keys() ^ expected}")
    for module, decls in examples.items():
        yield module, f"import {module}\n" + "".join(f"#check {n}\n" for n in decls)


def check_test_locations():
    for library in LIBRARIES:
        if library == "AlgorithmTests":
            continue
        for path in [ROOT / f"{library}.lean", *(ROOT / library).rglob("*.lean")]:
            for number, line in enumerate(path.read_text().splitlines(), 1):
                if re.match(r"^\s*(example|#guard|#eval|#check|#print|#reduce)\b", line):
                    yield f"{path.relative_to(ROOT)}:{number} belongs in AlgorithmTests"


def check_migration():
    moves = read_moves()
    for old, targets in moves.items():
        for name in targets:
            if name in moves or not ROOT.joinpath(*name.split(".")).with_suffix(".lean").is_file():
                yield f"{old} points to an obsolete or missing module {name}"
        comment = f"/- Example\nimport {old}\n-/\n"
        actual = migrate(comment + f"public import {old}\n", moves)
        expected = comment + "".join(f"public import {target}\n" for target in targets)
        if actual != expected or migrate(actual, moves) != actual:
            yield f"Incorrect or non-idempotent import migration for {old}"
    pair = "import MatrixAlgorithms.PairReduction\nimport MatrixAlgorithms.Reductions\n"
    if migrate(pair, moves) != "import MatrixKernels.Vector.Reduction\n":
        yield "Expected one import for the combined reduction API"


def check_source_maps():
    if LIBRARIES != PACKAGE["defaultTargets"]:
        yield "Include every library in the default build and kernel replay"
    for library in LIBRARIES:
        folder = ROOT / library
        guide = folder / "README.md"
        if not guide.is_file():
            yield f"Missing guide for {library}"
            continue
        source = guide.read_text()
        for topic in folder.iterdir():
            if topic.is_dir() and any(topic.rglob("*.lean")) and f"]({topic.name}/)" not in source:
                yield f"Add {topic.name} to the source map in {guide.relative_to(ROOT)}"
    # All three Lean tools must know the local roots. A missing library in
    # Replay would incorrectly treat its declarations as external dependencies.
    for tool in ("Audit.lean", "Replay.lean", "scripts/Catalog.lean"):
        source = (ROOT / tool).read_text()
        names = re.search(r"let (?:roots|libraries|libs) := #\[([^]]+)\]", source)
        if not names or re.findall(r"`(\w+)", names[1]) != LIBRARIES:
            yield f"Align the library list in {tool} with lakefile.toml"


def main():
    errors = [*check_test_locations(), *check_migration(), *check_source_maps()]
    snippets = []
    for guide in GUIDES:
        source = guide.read_text()
        errors.extend(check_links(guide, source))
        for block in re.finditer(r"^```lean\n(.*?)^```$", source, re.MULTILINE | re.DOTALL):
            line = source.count("\n", 0, block.start()) + 1
            snippets.append((f"{guide.relative_to(ROOT)}:{line}", block.group(1)))
    if not snippets:
        raise ValueError("No Lean examples found")
    topics = list(topic_examples())
    public = list(public_examples())
    with ThreadPoolExecutor(max_workers=4) as pool:
        for failure in pool.map(check_lean, [*snippets, *topics, *public]):
            if failure:
                errors.append(failure)
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"Checked {len(snippets)} guide snippets, {len(topics)} focused imports "
          f"and {len(public)} public roots.")


if __name__ == "__main__":
    main()
