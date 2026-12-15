#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lake env lean -j1 -DwarningAsError=true DirectedLowRank.lean | diff -u axioms.log -
echo "PASS: seven declarations, standard axioms only"
