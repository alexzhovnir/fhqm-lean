#!/usr/bin/env bash
# Fails if any forbidden proof-escape token appears in the Lean sources.
set -u
cd "$(dirname "$0")/.."
if grep -rnE '\bsorry\b|\badmit\b|^\s*axiom\s|native_decide' FHQM FHQMTest FHQM.lean FHQMTest.lean; then
  echo "Forbidden token found" >&2
  exit 1
fi
echo "OK: no sorry/admit/axiom/native_decide"
