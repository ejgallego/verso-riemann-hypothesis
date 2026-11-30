#!/usr/bin/env bash
# Run a command with ../riemann-hypothesis (sources, prebuilt GRH, TauCeti, and
# Mathlib) mounted read-only, so no Lake or Lean invocation can write traces,
# .nobuild files, or oleans there. Also exposes ../riemann-hypothesis/src on
# LEAN_SRC_PATH so external GitHub source links resolve cleanly.
# Usage: scripts/ro.sh lake build    |    scripts/ro.sh lake exe vbp build --verbose
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
rh="$(cd "$here/../riemann-hypothesis" && pwd)"
cd "$here"
export LEAN_SRC_PATH="${rh}/src${LEAN_SRC_PATH:+:${LEAN_SRC_PATH}}"
exec bwrap --dev-bind / / --ro-bind "$rh" "$rh" -- "$@"
