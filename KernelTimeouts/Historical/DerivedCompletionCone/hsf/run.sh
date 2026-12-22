#!/usr/bin/env bash
set -euo pipefail

mode=${1:?pair or root}
repeat=${2:?repeat number}
round="$HOME/hsf"
observer="$round/observer-stage1"
cd "$round/dcc-source"

export LEAN_NUM_THREADS=1 LAKE_JOBS=8
export LEAN_SYSROOT="$observer"
export LEAN_PATH="$observer/lib/lean:$("$HOME/.elan/bin/lake" env printenv LEAN_PATH)"
export LD_LIBRARY_PATH="$observer/lib/lean:$observer/lib:${LD_LIBRARY_PATH:-}"
export LEAN_DEFEQ_ANATOMY=counters DCC_NS_TARGET=HistoricalR2.realInlineCone
export RESV_ROOT_LOG=1 DCC_HB_CONTROL_LOG=1
export HSF_REPEAT="$repeat"
export HSF_MEASURE_LOG="$round/measurements.raw.tsv"

case "$mode" in
  pair)
    export HSF_PAIR_MODE=1
    if [[ "$repeat" == 1 ]]; then export HSF_PROP_LOG="$round/propositions.txt"; fi
    ;;
  root)
    export HSF_ROOT_MODE=1 HSF_ROUTE_LOG="$round/routes.raw.tsv"
    ;;
  *) exit 2 ;;
esac

free -g
timeout 3600 "$observer/bin/lean" -Dbackward.isDefEq.respectTransparency=false \
  -DmaxSynthPendingDepth=3 -Dwarn.sorry=false -DmaxHeartbeats=0 RealKernel.lean \
  > "$round/$mode$repeat.out" 2> "$round/$mode$repeat.err"
