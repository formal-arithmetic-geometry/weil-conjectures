#!/usr/bin/env bash
set -u
cd "$HOME/dcc-pt/base" || exit 2
export LEAN_PATH="$("$HOME/.elan/bin/lake" env printenv LEAN_PATH)"
export LEAN_DEFEQ_ANATOMY=counters DCC_PT_FUNCTOR_CAPTURE=1 LAKE_JOBS=16

for item in 'all 31' 'align_1_3 5' 'align_1 1' 'align_3 4' 'only_1 30' 'only_3 27'; do
  read -r run mask <<< "$item"
  df -h /
  used=$(df --output=pcent / | tail -1 | tr -dc '0-9')
  if (( used >= 90 )); then
    printf 'disk_stop run=%s use=%s%%\n' "$run" "$used"
    exit 90
  fi
  export DCC_HB_ALIGN_MASK="$mask"
  export DCC_PT_PATH_LOG="$HOME/dcc-pt-archive/$run-path.tsv.zst"
  export DCC_HB_SELECTED="$HOME/dcc-pt-archive/$run-functor-exprs.txt.zst"
  export DCC_HB_LOG="$HOME/dcc-pt/$run-checkpoints.jsonl"
  printf 'starting run=%s mask=%s\n' "$run" "$mask"
  timeout 3600 /usr/bin/time -v "$HOME/dcc-fu/lean-build/stage1/bin/lean" \
    -Dbackward.isDefEq.respectTransparency=false -DmaxSynthPendingDepth=3 \
    -DmaxHeartbeats=800000 "$HOME/dcc-hb/RealKernel.lean" \
    > "$HOME/dcc-pt/$run.out" 2> "$HOME/dcc-pt/$run.err"
  status=$?
  printf 'finished run=%s status=%s\n' "$run" "$status"
  rg 'target_exit|final_defeq_end' "$DCC_HB_LOG" | tail -3
  rg 'Maximum resident|Elapsed' "$HOME/dcc-pt/$run.err" | tail -2
  ls -lh "$DCC_PT_PATH_LOG" "$DCC_HB_SELECTED" 2>/dev/null
  if (( status != 0 )); then exit "$status"; fi
done
