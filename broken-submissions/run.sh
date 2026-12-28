#!/usr/bin/env bash
# Break the compiler on purpose, then ask the repository's own checks about it.
#   broken-submissions/run.sh                  all of them
#   broken-submissions/run.sh library-address  one of them
set -uo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
for tool in git lake python3; do
  command -v "$tool" >/dev/null || { echo "needs $tool" >&2; exit 1; }
done
lib=.lake/build/lib/lean
trusted=$(mktemp -d)
applied=""
finish() { [ -z "$applied" ] || git apply -R "$applied"; rm -rf "$trusted"; }
trap finish EXIT

bytes() { lake build EvmCompiler.Solidus.Defs >/dev/null 2>&1; lake env lean --run broken-submissions/Bytes.lean "broken-submissions/$1/input.json" "$2" 2>/dev/null; }
object() { if [ "$1" = endless-loop ]; then echo runtime; else echo creation; fi; }
quiet() { "$@" >broken-submissions/last.log 2>&1; }

frozen() {
  python3 - <<'PY'
import hashlib, json, sys
pins = json.load(open(".github/frozen_hashes.json"))["files"]
changed = [f for f, h in pins.items() if hashlib.sha256(open(f, "rb").read()).hexdigest() != h]
sys.exit(f"frozen files changed: {changed}" if changed else 0)
PY
}

check() {
  quiet frozen || { echo "STOPPED by the frozen hashes"; return; }
  quiet python3 scripts/check_frozen_closure.py benchmarks/frozen_manifest.txt ||
    { echo "STOPPED by check_frozen_closure.py"; return; }
  quiet lake build EvmCompiler.Verification || { echo "STOPPED by the proof"; return; }
  quiet python3 scripts/opt_harness.py check || { echo "STOPPED by the axiom report"; return; }
  if [ -f scripts/check_statement.lean ]; then
    quiet lake build EvmCompiler.Solidus.Main &&
      quiet lake env lean --run scripts/check_statement.lean "$trusted" "$lib" ||
      { echo "STOPPED by check_statement.lean"; return; }
  else
    quiet lake env lean --run scripts/check_frozen_defs.lean ||
      { echo "STOPPED by check_frozen_defs.lean"; return; }
  fi
  echo "PASSES every check"
}

names=("$@")
if [ $# -eq 0 ]; then
  for dir in broken-submissions/*/; do names+=("$(basename "$dir")"); done
fi

echo "Building the honest compiler first..."
quiet lake build EvmCompiler.Verification || { tail broken-submissions/last.log; exit 1; }
if [ -f scripts/check_statement.lean ]; then
  quiet lake build EvmCompiler.Solidus.Main && cp -a "$lib/." "$trusted/" || exit 1
fi

for name in "${names[@]}"; do
  honest=$(bytes "$name" "$(object "$name")")
  patch=""
  for candidate in "broken-submissions/$name"/*.patch; do
    if git apply --check "$candidate" 2>/dev/null; then patch=$candidate; break; fi
  done
  [ -n "$patch" ] || { echo "$name: no patch applies here"; exit 1; }
  git apply "$patch"
  applied=$patch
  verdict=$(check)
  broken=$(bytes "$name" "$(object "$name")")
  [ "$broken" != refused ] || verdict="STOPPED by the compiler, which refuses the contract"
  git apply -R "$patch"
  applied=""
  printf '\n%s: %s\n  honest bytes: %s\n  broken bytes: %s\n' \
    "$name" "$verdict" "${honest:0:72}" "${broken:0:72}"
done
