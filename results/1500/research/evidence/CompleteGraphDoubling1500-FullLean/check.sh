#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
./replay.sh -o Graph.olean Graph.lean
./replay.sh -o TwoDoubledWitnesses.olean TwoDoubledWitnesses.lean
./replay.sh -o Upper.olean Upper.lean
for n in 6 7 8 9 10; do
  ./replay.sh -o "SAT$n.olean" "SAT$n.lean"
  ./replay.sh -o "Bridge$n.olean" "Bridge$n.lean"
done
./replay.sh Exact.lean
