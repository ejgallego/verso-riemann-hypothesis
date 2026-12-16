#!/usr/bin/env bash
# Run a command with ./riemann-hypothesis (sources, prebuilt GRH, TauCeti, and
# Mathlib) mounted read-only, so no Lake or Lean invocation can write traces,
# .nobuild files, or oleans there. Also exposes the GRH and TauCeti source roots
# so external declaration links resolve in their owning checkouts.
# Usage: scripts/ro.sh lake build    |    scripts/ro.sh lake exe vbp build --verbose
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
rh="$here/riemann-hypothesis"
cd "$here"
export LEAN_SRC_PATH="${rh}/src:${rh}/.lake/packages/TauCeti${LEAN_SRC_PATH:+:${LEAN_SRC_PATH}}"
# VBP needs native ProofWidgets objects missing from the RH cache. Let Lake
# complete a private copy of that package's build outputs in the consumer.
widgets="$rh/.lake/packages/proofwidgets"
build="$widgets/.lake/build"
local_build="$here/.lake/proofwidgets/$(git -C "$widgets" rev-parse HEAD)"
if [[ ! -d "$local_build" ]]; then
  mkdir -p "$(dirname "$local_build")"
  staging="$(mktemp -d "$local_build.XXXXXX")"
  cp -a --reflink=auto "$build/." "$staging/"
  mv -T "$staging" "$local_build" || [[ -d "$local_build" ]]
fi
exec bwrap --dev-bind / / --ro-bind "$rh" "$rh" --bind "$local_build" "$build" -- "$@"
