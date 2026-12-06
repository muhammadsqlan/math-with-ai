#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
root="$(realpath -m ../../../.tools)"
m="${MATHLIB_ROOT:-$root/mathlib4}"
export PATH="${LEAN_BIN_DIR:-$root/lean-4.19.0-linux/bin}:$PATH"
export LEAN_PATH="$PWD:$m/.lake/build/lib/lean:$(find "$m/.lake/packages" -path '*/.lake/build/lib/lean' -type d | paste -sd:)"
lean --version
lean -j1 -DElab.async=false -o FenceRatio1109.olean FenceRatio1109.lean
lean -j1 -DElab.async=false -o FenceRecurrence1109.olean FenceRecurrence1109.lean
lean -j1 -DElab.async=false Insertion1109.lean
lean -j1 -DElab.async=false WeakMaps1109.lean
