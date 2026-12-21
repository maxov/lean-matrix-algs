"""Run with lake env python3 scripts/check-tutorials.py after lake build."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT / "docs/TOPICS.md"
GUIDES = [ROOT / "README.md", ROOT / "CONTRIBUTING.md",
          *sorted(ROOT.glob("*/README.md")), *sorted(ROOT.glob("docs/*.md"))]
NAMESPACES = {"Discrepancy": "MatrixDiscrepancy", "NonuniformCut": "SC"}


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
    # The path, rather than the friendly table label, determines the actual import.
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
        lib, _, suffix = module.partition(".")
        if label not in (module, suffix):
            raise ValueError(f"Import label {label} disagrees with {module}")
        prefix = NAMESPACES.get(lib, lib)
        symbols = re.findall(r"`([\w.]+)`", declarations)
        if not symbols:
            raise ValueError(f"Expected a declaration in {line}")
        names[module].update(f"{prefix}.{name}" for name in symbols)
    if not names:
        raise ValueError("No topic imports found")
    for module, decls in names.items():
        yield module, f"import {module}\n" + "".join(f"#check {n}\n" for n in sorted(decls))


def check_test_locations():
    for tests in ROOT.glob("*/Tests.lean"):
        for path in [tests.parent.with_suffix(".lean"), *tests.parent.rglob("*.lean")]:
            if (tests.parent / "Tests" in path.parents or path.stem.endswith(("Checks", "Examples"))
                    or path.stem in {"ChooseCheck", "Tutorial", "Regression", "Tests"}):
                continue
            for number, line in enumerate(path.read_text().splitlines(), 1):
                if re.match(r"^\s*(example|#guard|#eval|#check|#print|#reduce)\b", line):
                    yield f"{path.relative_to(ROOT)}:{number} belongs in {tests.parent.name}.Tests"


def main():
    errors = list(check_test_locations())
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
    with ThreadPoolExecutor(max_workers=4) as pool:
        for failure in pool.map(check_lean, [*snippets, *topics]):
            if failure:
                errors.append(failure)
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"Checked {len(snippets)} guide snippets and {len(topics)} focused imports.")


if __name__ == "__main__":
    main()
