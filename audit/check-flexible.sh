#!/usr/bin/env bash
# Standalone supplement. The main verification does not depend on this check.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$(cd "$tmp" && pwd)"
flags=(-j1 -DwarningAsError=true -DElab.async=false -DmaxHeartbeats=20000000)
lean --version
(cd src && lean "${flags[@]}" -o "$LEAN_PATH/WMCore.olean" WMCore.lean)
(cd audit && lean "${flags[@]}" -o "$LEAN_PATH/FlexibleLower.olean" FlexibleLower.lean) | tee "$tmp/axioms.txt"
for name in avoids bothConstructions edgeDifference; do
  grep -Fxq "'FlexibleLower.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/axioms.txt"
done
leanchecker --fresh -v FlexibleLower
echo 'Supplementary lower-bound check passed.'
