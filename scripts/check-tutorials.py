"""Check every Lean block in the library guides with lake env python3 scripts/check-tutorials.py."""
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parents[1]
guides = [root / "README.md", *sorted(root.glob("*/README.md"))]
count = 0
for guide in guides:
    source = guide.read_text()
    for example in re.finditer(r"^```lean\n(.*?)^```$", source, re.MULTILINE | re.DOTALL):
        line = source.count("\n", 0, example.start()) + 1
        print(f"Checking {guide.relative_to(root)} at line {line}", flush=True)
        subprocess.run(
            ["lean", "-DautoImplicit=false", "--stdin"],
            input=example.group(1), text=True, check=True, cwd=root,
        )
        count += 1
if not count:
    raise SystemExit("No Lean examples found")
print(f"Checked {count} independent examples.")
