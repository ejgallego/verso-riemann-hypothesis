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
exec bwrap --dev-bind / / --ro-bind "$rh" "$rh" -- "$@"
