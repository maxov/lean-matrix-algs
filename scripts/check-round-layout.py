"""After lake build, check downstream proofs with a different saved register layout."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from roots import DIRECTORIES

ROOT = Path(__file__).resolve().parents[1]
TARGETS = ["Tests.Graph.MatchingRound", "Examples.Congestion",
           "Applications.Cut.Uniform.Reference.Complete",
           "Applications.Cut.Uniform.Family.Run", "Applications.Cut.Uniform.Fixed.Verified"]


def main():
    # Isolate both the source edit and all rebuilt objects. Share only dependencies.
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        work = Path(tmp)
        for tree in (*DIRECTORIES, "Tests", "Examples"):
            shutil.copytree(ROOT / tree, work / tree)
        for file in [*ROOT.glob("*.lean"), ROOT / "lakefile.toml", ROOT / "lean-toolchain",
                     ROOT / "lake-manifest.json"]:
            shutil.copy2(file, work)
        shutil.copytree(ROOT / ".lake/build", work / ".lake/build")
        (work / ".lake/packages").symlink_to(ROOT / ".lake/packages", target_is_directory=True)
        layout = work / "Algorithms/Graph/FairFlow/SaveRound.lean"
        source = layout.read_text()
        slots = re.search(r"^def savedRound : List Reg := \[([\d, ]+)\]$", source, re.MULTILINE)
        if not slots:
            raise ValueError("Update the layout experiment for the current savedRound")
        changed = ",".join(reversed(slots[1].split(",")))
        if changed == slots[1]:
            raise ValueError("Reversal no longer changes the layout")
        layout.write_text(source[:slots.start(1)] + changed + source[slots.end(1):])
        subprocess.run(["lake", "build", *TARGETS], cwd=work, check=True)


if __name__ == "__main__":
    main()
