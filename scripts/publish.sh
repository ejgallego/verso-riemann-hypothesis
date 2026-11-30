#!/usr/bin/env bash
# Publish `_out/site/html-multi/` to https://x80.org/rh-bp/ and ejgallego/rh-bp.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
site="$here/_out/site/html-multi"
if [[ ! -f "$site/index.html" ]]; then
  echo "Missing built site at $site; run ./scripts/ro.sh lake exe vbp build first." >&2
  exit 1
fi

rh_rev="$(git -C "$here/riemann-hypothesis" rev-parse --short HEAD)"
bp_rev="$(git -C "$here" rev-parse --short HEAD 2>/dev/null || echo uncommitted)"

echo "Syncing $site -> x80.org:/srv/www/rh-bp/"
rsync -avz --delete "$site/" x80.org:/srv/www/rh-bp/

stage="$(mktemp -d /tmp/rh-bp-publish.XXXXXX)"
trap 'rm -rf "$stage"' EXIT
git clone https://github.com/ejgallego/rh-bp.git "$stage"
rsync -a --delete --exclude '.git' --exclude '.nojekyll' "$site/" "$stage/"
touch "$stage/.nojekyll"
git -C "$stage" add -A
if git -C "$stage" diff --cached --quiet; then
  echo "ejgallego/rh-bp is already up to date."
else
  git -C "$stage" commit -S -m "chore: update GRH Verso Blueprint (rh@${rh_rev}, bp@${bp_rev})"
  git -C "$stage" push origin main
fi
