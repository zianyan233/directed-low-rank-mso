#!/bin/sh
set -eu
cd "$(dirname "$0")"
lock=/tmp/math-sprint-lean-build.lock
while ! mkdir "$lock" 2>/dev/null; do sleep 2; done
trap 'rmdir "$lock"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
rc=0
{
  lean --version
  printf '%s\n' 'lake env lean -DwarningAsError=true DirectedLowRank.lean'
  lake env lean -DwarningAsError=true DirectedLowRank.lean || rc=$?
  printf 'lean_exit=%s\n' "$rc"
} > build.log 2>&1
cat build.log
exit "$rc"
