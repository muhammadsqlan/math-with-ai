#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
for f in CertifiedCore BroadcastGraph BroadcastMarks BroadcastPatterns BroadcastBox PeriodCount OctagonPatches DensityArithmetic FullDensity PatchIdentification; do
  lean -j1 -o "$f.olean" "$f.lean"
done
