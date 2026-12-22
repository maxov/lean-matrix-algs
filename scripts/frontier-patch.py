"""Check and emit standalone Frontier candidates, leaving the dependency unchanged."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]


def candidate(target, base, extension, namespace):
    """Combine a contract and its lemmas, dropping the local module dependency."""
    parts = [root.joinpath(*name.split(".")).with_suffix(".lean").read_text()
             for name in (base, extension)]
    imports = []
    bodies = []
    for source in parts:
        header, marker, body = source.partition("/-!")
        if not marker:
            raise ValueError(f"Unrecognized module header in {base} or {extension}")
        imports.extend(line for line in header.splitlines()
                       if line.startswith("public import ") and line != f"public import {base}")
        body = body.replace("RAMLib", namespace).replace(f"open {namespace}\n", "")
        bodies.append(marker + body)
    combined = "module\n\n" + "\n".join(sorted(set(imports))) + "\n\n" + "\nend\n\n".join(bodies)
    filename = f"CslibFrontier/Computability/{target}.lean"
    print(f"Checking {filename}", file=sys.stderr)
    subprocess.run(
        ["lean", "-DautoImplicit=false", "--stdin"], cwd=root, input=combined,
        stdout=sys.stderr, text=True, check=True,
    )
    lines = combined.splitlines()
    return "\n".join([
        f"diff --git a/{filename} b/{filename}", "new file mode 100644",
        "--- /dev/null", f"+++ b/{filename}", f"@@ -0,0 +1,{len(lines)} @@",
        *("+" + line for line in lines),
    ])


if __name__ == "__main__":
    recursion = candidate("Program/TailRec", "Algorithms.Foundations.Recursion.TailRec",
                          "Algorithms.Machine.Program.Recursion", "Cslib.Program")
    frames = candidate("GenericRAM/Frame", "Algorithms.Machine.Memory.Frame",
                       "Algorithms.Machine.Memory.Scratch", "Cslib.GenericRAM")
    print(recursion)
    print(frames)
