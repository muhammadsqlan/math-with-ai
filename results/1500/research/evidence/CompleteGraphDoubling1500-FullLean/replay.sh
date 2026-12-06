#!/usr/bin/env bash
set -euo pipefail
s="${LEAN_SETUP:-/workspace/scratch/bbfc8ba79876/.tools}"
m="$s/mathlib4"
export LEAN_PATH="$PWD:$m/.lake/build/lib/lean:$(find "$m/.lake/packages" -path '*/.lake/build/lib/lean' -type d | paste -sd:)"
"$s/lean-4.19.0-linux/bin/lean" -Dlinter.unusedTactic=false -Dlinter.unreachableTactic=false "$@"
