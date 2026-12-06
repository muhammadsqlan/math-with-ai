#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
root="$(realpath -m ../../../.tools)"
m="${MATHLIB_ROOT:-$root/mathlib4}"
export PATH="${LEAN_BIN_DIR:-$root/lean-4.19.0-linux/bin}:$PATH"
export LEAN_PATH="$PWD:$PWD/_extra:$m/.lake/build/lib/lean:$(find "$m/.lake/packages" -path '*/.lake/build/lib/lean' -type d | paste -sd:)"
if [[ ! -f "$m/.lake/build/lib/lean/Mathlib/RingTheory/Polynomial/Bernstein.olean" ]]; then
  mkdir -p _extra
  cp -as --no-clobber "$m/.lake/build/lib/lean/Mathlib" _extra/ || true
  python3 build_import.py Mathlib.RingTheory.Polynomial.Bernstein
fi
lean --version
for f in FenceRatio1109 FenceRecurrence1109 Insertion1109 WeakMaps1109 PermutationBridge1109; do
  lean -j1 -DElab.async=false -o "$f.olean" "$f.lean"
done
for f in PermutationCount1109 Bernstein1109 Integration1109 WeakTransfer1109 WeakSymmetry1109 ForwardBasis1109; do
  lean -j1 -DElab.async=false -o "$f.olean" "$f.lean"
done
lean -j1 -DElab.async=false GlobalBridge1109.lean
