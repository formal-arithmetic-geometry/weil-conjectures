#!/usr/bin/env bash
set -euo pipefail

round=$HOME/wtl
project=$HOME/u9w/wtl-dcc
df -h /
usage=$(df -P / | awk 'NR == 2 {gsub(/%/, "", $5); print $5}')
test "$usage" -lt 89 || { echo 'disk gate reached' >&2; exit 89; }
scratch=$(du -sk "$round" "$HOME/wtl-archive" "$project" | awk '{sum += $1} END {print sum}')
test "$scratch" -lt 8388608 || { echo 'scratch gate reached' >&2; exit 90; }

export LAKE_JOBS=1 LEAN_SYSROOT=$HOME/mdpv/observer-fast
export LEAN_DEFEQ_ANATOMY=counters LEAN_DEFEQ_MIN_MS=1000000
export RESV_ROOT_LOG=1 DCC_HB_CONTROL_LOG=1 MWQL_STOP_AT_LIFT=1
export DCC_NS_TARGET=HistoricalR2.realInlineCone
export DCC_LB_CELL=B2 DCC_LB_TRACE=1 DCC_NS_DECISION_LOG=1
export DCC_LB_KERNEL_HASH=1768076812 DCC_NS_REPLAY_HASH=1768076812
cd "$project"
export LEAN_PATH="$LEAN_SYSROOT/lib/lean:$(~/.elan/bin/lake env printenv LEAN_PATH)"
export LD_LIBRARY_PATH="$LEAN_SYSROOT/lib/lean:$LEAN_SYSROOT/lib:${LD_LIBRARY_PATH:-}"
/usr/bin/time -f 'elapsed_s=%e user_s=%U system_s=%S maxrss_kb=%M' \
  -o "$round/wrapper.time" timeout 3600 "$LEAN_SYSROOT/bin/lean" \
  -Dbackward.isDefEq.respectTransparency=false -DmaxSynthPendingDepth=3 \
  -Dwarn.sorry=false -DmaxHeartbeats=800000 \
  -o "$round/BoundaryReplay.olean" BoundaryReplay.lean \
  > "$round/wrapper.out" 2> "$round/wrapper.err"
df -h /
