#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
for f in SixBoxes1087 NormalizeEndpoints GeometricIncidence CornerOrbits419 CodedEdgeBridge Assembly AxisSymmetry RelabelCorners FullSharpness; do
  lean -o "$f.olean" "$f.lean"
done
