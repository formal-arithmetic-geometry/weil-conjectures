#!/usr/bin/env bash
set -euo pipefail

cell=${1:?cell required}
case "$cell" in
  inline-mismatched) hash=2936456747 ;;
  inline-aligned) hash=2936456747 ;;
  abbrev-mismatched) hash=2267997955 ;;
  abbrev-aligned) hash=2267997955 ;;
  def-mismatched) hash=584156210 ;;
  def-aligned) hash=584156210 ;;
  reducible-mismatched) hash=4178257624 ;;
  reducible-aligned) hash=4178257624 ;;
  one-sided-def-mismatched) hash=584156210 ;;
  *) printf 'unknown cell: %s\n' "$cell" >&2; exit 2 ;;
esac

cd "$HOME/dcc-ns/base"
df -h /
used=$(df -P / | awk 'NR == 2 { gsub(/%/, "", $5); print $5 }')
if (( used >= 90 )); then
  printf 'disk threshold reached: %s%%\n' "$used" >&2
  exit 3
fi

export LEAN_PATH="$("$HOME/.elan/bin/lake" env printenv LEAN_PATH)"
export DCC_NS_CELL="$cell"
export DCC_NS_REPLAY_HASH="$hash"
export DCC_NS_REPLAY_LIMIT=1
export DCC_NS_DECISION_LOG=1
export LEAN_DEFEQ_ANATOMY=counters
export DCC_HB_LOG="$HOME/dcc-ns/$cell-checkpoints.jsonl"
export DCC_HB_SELECTED="$HOME/dcc-ns-archive/$cell-selected.txt.zst"
export DCC_PT_PATH_LOG="$HOME/dcc-ns-archive/$cell-path.tsv.zst"
ulimit -v 80000000

printf 'cell=%s rootRightHash=%s maxHeartbeats=800000 timeout=3600 LAKE_JOBS=16\n' "$cell" "$hash"
LAKE_JOBS=16 timeout 3600 /usr/bin/time -v \
  "$HOME/dcc-fu/lean-build/stage1/bin/lean" \
  -Dbackward.isDefEq.respectTransparency=false \
  -DmaxSynthPendingDepth=3 -DmaxHeartbeats=800000 \
  "$HOME/dcc-ns/Replay.lean" \
  > "$HOME/dcc-ns/$cell.out" 2> "$HOME/dcc-ns/$cell.err"
