"""Look up or migrate flat and intermediate imports to the current libraries. Preview changes unless --write is given."""
import argparse
import difflib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT / "docs/imports.tsv"
IMPORT = re.compile(
    r"^([ \t]*(?:(?:meta|public|private)[ \t]+)*import[ \t]+(?:all[ \t]+)?)"
    r"([\w.]+)(?=[ \t\r\n]|--|/-|$)"
)


def read_moves():
    moves = {}
    for line in TABLE.read_text(encoding="utf-8").splitlines():
        old, targets = line.split("\t")
        if old in moves or not targets:
            raise ValueError(f"Invalid migration for {old}")
        moves[old] = targets.split()
    return moves


def header_code(line, depth):
    """Mask nested block and line comments without shifting source positions."""
    chars = list(line)
    i = 0
    while i < len(line):
        if line.startswith("/-", i):
            depth += 1
        elif depth and line.startswith("-/", i):
            depth -= 1
        elif not depth and line.startswith("--", i):
            return "".join(chars[:i]), depth
        else:
            if depth:
                chars[i] = " "
            i += 1
            continue
        chars[i:i+2] = "  "
        i += 2
    return "".join(chars), depth


def migrate(text, moves):
    lines = text.splitlines(keepends=True)
    depth = 0
    seen = set()
    for i, line in enumerate(lines):
        code, depth = header_code(line, depth)
        match = IMPORT.match(code)
        if not match:
            if code.strip() not in ("", "module", "prelude"):
                break
            continue
        if match[2] not in moves:
            seen.add(match[0].strip())
            continue
        # Some old imports converge on one module. Keep any attached comments.
        targets = moves[match[2]]
        if line.strip() == match[0].strip():
            targets = [m for m in targets if (match[1] + m).strip() not in seen]
        if not targets:
            lines[i] = ""
            continue
        seen.update((match[1] + m).strip() for m in targets)
        newline = "\r\n" if line.endswith("\r\n") else "\n"
        modules = (newline + match[1]).join(targets)
        lines[i] = line[:match.start(2)] + modules + line[match.end(2):]
    return "".join(lines)


def sources(paths):
    for path in paths:
        if path.is_symlink():
            continue
        if path.is_dir():
            yield from sources(sorted(p for p in path.iterdir() if not p.name.startswith(".")))
        elif path.suffix == ".lean":
            yield path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--lookup", metavar="OLD_MODULE")
    mode.add_argument("--write", action="store_true", help="apply the preview to the supplied files")
    parser.add_argument("paths", type=Path, nargs="*", help="Lean files or source directories")
    args = parser.parse_args()
    moves = read_moves()
    if args.lookup:
        if args.paths:
            parser.error("--lookup takes one module name")
        current = ROOT.joinpath(*args.lookup.split(".")).with_suffix(".lean")
        if args.lookup not in moves and not current.is_file():
            parser.error(f"unknown module {args.lookup}")
        for module in moves.get(args.lookup, [args.lookup]):
            print(f"import {module}")
        return
    if not args.paths or any(not p.exists() for p in args.paths):
        parser.error("provide existing files or directories")
    for path in sorted(set(sources(args.paths))):
        before = path.read_bytes().decode("utf-8")
        after = migrate(before, moves)
        if before == after:
            continue
        if args.write:
            path.write_bytes(after.encode("utf-8"))
            print(path)
        else:
            print("".join(difflib.unified_diff(
                before.splitlines(True), after.splitlines(True), str(path), str(path)
            )), end="")


if __name__ == "__main__":
    main()
