#!/usr/bin/env bash
# Run with lake env bash verify.sh.
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
objects="$(mktemp -d)"
trap 'rm -rf "$objects"' EXIT
export LEAN_PATH="$objects:${LEAN_PATH:-}"
lean --version
for module in GGMNIRAAlgebra GGMNIRAPoles GGMNIRATree GGMNIRAPositive GGMNIRANormalize GGMNIRAModel GGMNIRASchur GGMNIRADominance GGMNIRATopPair GGMNIRAWeights GGMNIRATheorem GGMNIRASensitivity; do
  echo "Checking $module.lean"
  lean --root="$root" -E warning -o "$objects/$module.olean" "$root/$module.lean"
done
echo 'Lean exit code: 0 (all modules)'
