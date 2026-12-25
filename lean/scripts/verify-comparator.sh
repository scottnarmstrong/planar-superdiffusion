#!/usr/bin/env bash
# Check the comparators (Comparator/<KEY>/): the theorem of Solution.lean must have exactly the type stated in Challenge.lean,
# every definition behind it must be the same in both files, only propext, Classical.choice and Quot.sound may occur, and the proof is
# replayed by Lean's kernel and by two independent kernels (NanoDa and con-ron). All programs belong to the toolchain of the project;
# bubblewrap (bwrap) must be installed and allowed to create user namespaces.
# Usage, after `lake build Comparator`: scripts/verify-comparator.sh [KEY ...]   (default: every Comparator/*/comparator.json)
set -euo pipefail
cd "$(dirname "$0")/.."
for command in bwrap lake lean python3; do
  command -v "$command" >/dev/null 2>&1 || { echo "error: $command is required" >&2; exit 1; }
done
prefix=$(lean --print-prefix)
for tool in leanexport nanoda_bin con-ron; do
  [ -x "$prefix/bin/$tool" ] || { echo "error: the toolchain does not contain $tool" >&2; exit 1; }
done
keys=("$@"); [ ${#keys[@]} -gt 0 ] || keys=($(ls Comparator/*/comparator.json | cut -d/ -f2))
config=$(mktemp "${TMPDIR:-/tmp}/comparator.XXXXXX"); trap 'rm -f "$config"' EXIT
for key in "${keys[@]}"; do
  python3 - "Comparator/$key/comparator.json" "$config" "$prefix" <<'PY'
import json, sys
source, target, prefix = sys.argv[1:]
data = json.load(open(source, encoding="utf-8"))
data.pop("enable_nanoda", None)
data["external_kernels"] = {"nanoda": [f"{prefix}/bin/nanoda_bin"], "con-ron": [f"{prefix}/bin/con-ron"]}
json.dump(data, open(target, "w", encoding="utf-8"), indent=2)
PY
  lake comparator --config "$config"
  echo "COMPARATOR PASSED $key"
done
