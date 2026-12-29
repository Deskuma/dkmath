#!/usr/bin/env python3

import argparse
import re
from pathlib import Path
from collections import defaultdict

parser = argparse.ArgumentParser(description="Fix Lean haveI/letI linter warnings.")
parser.add_argument("--log", type=Path, default=Path("__build.log"))
parser.add_argument("--root", type=Path, default=Path("."))
parser.add_argument("--apply", action="store_true")
args = parser.parse_args()

log = args.log.read_text(encoding="utf-8", errors="replace")

# Remove ANSI escape sequences.
log = re.sub(r"\x1b\[[0-?]*[ -/]*[@-~]", "", log)

# Extract warning blocks.
blocks = re.split(
    r"(?=^(?:warning|error|info|trace): )",
    log,
    flags=re.MULTILINE,
)

location = re.compile(r"^warning: (.+?\.lean):(\d+):(\d+):")

recommendation = re.compile(r"`(let|have)` is preferred over `(letI|haveI)`")

edits = defaultdict(set)

for block in blocks:
    pos = location.search(block)
    rule = recommendation.search(block)

    if not pos or not rule:
        continue

    filename, line, column = pos.groups()
    new, old = rule.groups()

    if old != new + "I":
        continue

    relative = Path(filename)

    # Only modify project source files.
    if (
        relative.is_absolute()
        or ".." in relative.parts
        or relative.parts[0] not in ("DkMath", "DkMathTest")
    ):
        continue

    path = args.root / relative

    edits[path].add((int(line), int(column), old, new))

changed_files = 0
replacements = 0
skipped = 0

for path, operations in sorted(edits.items()):
    if not path.is_file() or path.is_symlink():
        print(f"SKIP: {path}")
        skipped += len(operations)
        continue

    original = path.read_bytes().decode("utf-8")
    lines = original.splitlines(keepends=True)
    changed = False

    # Work backwards to preserve source positions.
    for line, column, old, new in sorted(operations, reverse=True):
        index = line - 1

        if not 0 <= index < len(lines):
            skipped += 1
            continue

        source = lines[index]

        # Validate the exact token at the reported position.
        pattern = re.compile(r"(?<![\w.'])" + re.escape(old) + r"(?![\w.'])")

        match = pattern.match(source, column)

        if not match:
            print(f"SKIP: {path}:{line}:{column} " f"expected {old}")
            skipped += 1
            continue

        lines[index] = source[: match.start()] + new + source[match.end() :]

        print(f"{path}:{line}:{column}: " f"{old} -> {new}")

        changed = True
        replacements += 1

    if changed:
        changed_files += 1

        if args.apply:
            path.write_bytes("".join(lines).encode("utf-8"))

print("\n=== Summary ===")
print(f"FILES={changed_files}")
print(f"REPLACEMENTS={replacements}")
print(f"SKIPPED={skipped}")
print(f"MODE={'APPLY' if args.apply else 'DRY-RUN'}")
