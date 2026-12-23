#!/bin/bash
# Set the release date of the version being released (1.0.0, ...; run once, from any directory, on the commit that will be tagged).
# No argument. The date is today's UTC date (`date -u +%F`), so that it is never in the future for GitHub or Zenodo.
# Steps: replace every "<date to be filled at release>" in README.md; set date-released in CITATION.cff
# and delete its RELEASE comment line; regenerate SHA256SUMS; verify it with shasum -a 256 -c.
set -eu
[ "$#" -eq 0 ] || { echo "usage: scripts/set_release_date.sh   (no argument)" >&2; exit 2; }
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
D="$(date -u +%F)"
case "$D" in [0-9][0-9][0-9][0-9]-[0-9][0-9]-[0-9][0-9]) ;; *) echo "bad date: $D" >&2; exit 1;; esac
export D
perl -pi -e 's/<date to be filled at release>/$ENV{D}/g' README.md
perl -pi -e 's/^date-released: .*/date-released: $ENV{D}/; $_ = "" if /^# RELEASE:/' CITATION.cff
if grep -n 'to be filled' README.md CITATION.cff; then echo "placeholder left over" >&2; exit 1; fi
grep -q "^date-released: $D\$" CITATION.cff || { echo "date-released not set" >&2; exit 1; }
if grep -n '^# RELEASE' CITATION.cff; then echo "RELEASE comment left over" >&2; exit 1; fi
find . -path ./.git -prune -o -type f ! -name SHA256SUMS -print | sed 's|^\./||' | LC_ALL=C sort | xargs shasum -a 256 > SHA256SUMS
shasum -a 256 -c SHA256SUMS > /dev/null
echo "release date set to $D; SHA256SUMS regenerated and verified ($(wc -l < SHA256SUMS | tr -d ' ') files)"
