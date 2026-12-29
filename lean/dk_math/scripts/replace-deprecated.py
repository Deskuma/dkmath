#!/usr/bin/env python3

import argparse
import re
from pathlib import Path
from collections import Counter, defaultdict

parser = argparse.ArgumentParser(
    description="Replace deprecated Lean identifiers from build logs."
)
parser.add_argument("--log", type=Path, default=Path("__build.log"))
parser.add_argument("--apply", action="store_true")
parser.add_argument("--root", type=Path, default=Path("."))
args = parser.parse_args()

log = args.log.read_text(encoding="utf-8", errors="replace")

# Remove ANSI escape sequences.
log = re.sub(r"\x1b\[[0-?]*[ -/]*[@-~]", "", log)

# Deprecated declaration names.
name_pattern = re.compile(r"`([^`\n]+)` has been deprecated:" r"\s*[Uu]se `([^`\n]+)`")

# Deprecated import paths.
import_pattern = re.compile(
    r"'([^'\n]+)' has been deprecated:"
    r"\s*please replace this import by"
    r"\s*import\s+([^\s]+)"
)

# Collect replacement candidates.
candidates = defaultdict(set)

for pattern in (name_pattern, import_pattern):
    for old, new in pattern.findall(log):
        if old != new:
            candidates[old].add(new)

# Accept identifier-like replacements only.
identifier = re.compile(r"[\w.'₀-₉]+", re.UNICODE)

# Generic lemmas requiring manual argument adjustment.
manual = {
    "map_mul",
    "map_add",
    "map_pow",
    "map_zero",
    "map_one",
    "smul_apply",
}

replacements = {}

for old, targets in sorted(candidates.items()):
    if len(targets) != 1:
        print(f"CONFLICT: {old} -> {sorted(targets)}")
        continue

    new = next(iter(targets))

    if new in manual or not identifier.fullmatch(old) or not identifier.fullmatch(new):
        print(f"MANUAL: {old} -> {new}")
        continue

    replacements[old] = new

print("\n=== Replacement dictionary ===")

for old, new in replacements.items():
    print(f"{old} -> {new}")

if not replacements:
    print("No replacement candidates.")
    raise SystemExit(0)

# Longest match first; avoid partial identifier replacement.
alternatives = "|".join(
    re.escape(name) for name in sorted(replacements, key=len, reverse=True)
)

pattern = re.compile(r"(?<![\w.'₀-₉])" r"(?:" + alternatives + r")" r"(?![\w.'₀-₉])")

total = Counter()
changed_files = 0

print("\n=== Source files ===")

for directory in ("DkMath", "DkMathTest"):
    root = args.root / directory

    if not root.is_dir():
        continue

    for path in sorted(root.rglob("*.lean")):
        if path.is_symlink():
            continue

        original = path.read_bytes().decode("utf-8")
        local = Counter()

        def replace(match):
            old = match.group(0)
            local[old] += 1
            return replacements[old]

        updated = pattern.sub(replace, original)

        if updated == original:
            continue

        changed_files += 1
        total.update(local)

        print(f"\n{path}")

        for old, count in sorted(local.items()):
            print(f"  {count:4d}  " f"{old} -> {replacements[old]}")

        if args.apply:
            path.write_bytes(updated.encode("utf-8"))

print("\n=== Summary ===")

for old, count in total.most_common():
    print(f"{count:5d}  {old} -> {replacements[old]}")

print(f"\nRULES={len(replacements)}")
print(f"FILES={changed_files}")
print(f"REPLACEMENTS={sum(total.values())}")
print(f"MODE={'APPLY' if args.apply else 'DRY-RUN'}")
