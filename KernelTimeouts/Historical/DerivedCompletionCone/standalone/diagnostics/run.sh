#!/bin/bash
# Reruns the DCC measurements of PREVENTION-REPORT.md on ../DccStandaloneNoSorry.lean.
#   ./run.sh setup        compile the standalone file to an .olean (about 6 minutes)
#   ./run.sh NAME...      do the runs with these names; results go to out/NAME.*
#   ./run.sh list         print all names with the file and the settings they use
# Set before use:
#   LEAN_PATH     the .olean directories of Mathlib and its dependencies (`lake env printenv LEAN_PATH`)
#   LEAN_TRACE    `lean` built with KernelTimeouts/DefeqTrace/defeq-trace.patch
#   LEAN_SWITCH   `lean` built with ../../prevention/kernel-switches.patch
#   LEAN_PAIR     `lean` built with ../../explicit-zero/repro/observer.patch
# All three are Lean 4.33.1, and so is the `lean` that `setup` uses. A run of the slow comparison takes about 20 minutes and up to 40 GB.
cd "$(dirname "$0")" || exit 1; mkdir -p out

HG=CategoryTheory.Preadditive.homGroup; SUB=CategoryTheory.Preadditive.fullSubcategory
D=mapBifunctorHomologicalComplexObj._proof_; FC=CategoryTheory.functorCategoryPreadditive._proof_
# Families of proofs (section 3). `A$`: the name ends with A.
FUNCTOR='CategoryTheory.Functor.uncurry._proof_,CategoryTheory.Functor.map₂HomologicalComplex._proof_,CategoryTheory.Quotient.lift₂._proof_,bifunctorMapHomotopyCategory._proof_4'
OUTSIDE="$FUNCTOR,CategoryTheory.Quotient.lift._proof_,HomologicalComplex.instHasTensorOfHasTensorX,ShrinkHoms.instCategory._proof_,curriedTensor_hasLeftDerivedFunctor₂"
LAWS="Function.Injective.,AddZeroClass.,$SUB._proof_,${FC}2\$"; for i in $(seq 5 40); do LAWS="$LAWS,${FC}$i\$"; done
OPS="${FC}1,${FC}3,${FC}4,instAddHomFunctor._proof_,instNegHomFunctor._proof_,instSubHomFunctor._proof_,LinearMap."

# NAME  KIND  FILE  SETTINGS
runs() {
  t() { echo "$1 trace Steps DEFEQ_NAME=$HG DEFEQ_MIN=${3:-20000} $2"; }
  t s_none ""
  t s_respect "DEFEQ_SKIP=CategoryTheory.Quotient.lift._proof_1\$"
  t s_exist "DEFEQ_SKIP=HomologicalComplex.instHasTensorOfHasTensorX"
  t s_mapcomp "DEFEQ_SKIP=Functor.uncurry._proof_3\$"
  t s_functor "DEFEQ_SKIP=$FUNCTOR"
  t s_outside "DEFEQ_SKIP=$OUTSIDE"
  t s_ops "DEFEQ_SKIP=$OPS"
  t s_law "DEFEQ_SKIP=$LAWS"
  t s_inside "DEFEQ_SKIP=$LAWS,$OPS"
  t s_both "DEFEQ_SKIP=$OUTSIDE,$LAWS,$OPS"
  t s_shape "DEFEQ_SKIP=${D}1\$,${D}2\$"
  t s_square "DEFEQ_SKIP=${D}3\$,${D}4\$"
  t s_zero "DEFEQ_SKIP=${D}1\$,${D}2\$,${D}3\$,${D}4\$"
  t s_zero5 "DEFEQ_SKIP=$D"
  t s_p5 "DEFEQ_SKIP=${D}5\$"
  t s_all "DEFEQ_SKIP=e,a,i,o" 1
  t g_own "DEFEQ_SUBST=$SUB:Fix.fullSubcategory"
  t g_direct "DEFEQ_SUBST=$SUB:Alt.direct"
  t g_sameZero "DEFEQ_SUBST=$SUB:Alt.sameZero"
  t g_inherited "DEFEQ_SUBST=$SUB:Alt.inherited"
  echo "n_def trace DccNamedDef KQ_STEPS=1 DEFEQ_MIN=1"
  echo "n_reducible trace DccNamedReducibleDef KQ_STEPS=1 DEFEQ_MIN=1"
  echo "n_abbrev trace DccNamedAbbrev KQ_STEPS=1 DEFEQ_MIN=1"
  echo "n_raw trace DccControlRawBody KQ_STEPS=1 DEFEQ_NAME=$HG DEFEQ_MIN=20000"
  echo "n_out trace DccControlWrittenOut KQ_STEPS=1 DEFEQ_NAME=$HG DEFEQ_MIN=20000"
  echo "n_stop trace WhereItStops DEFEQ_NAME=$HG DEFEQ_MIN=1"
  echo "tensorLeft_steps trace StepsReducible DEFEQ_NAME=$HG DEFEQ_MIN=1"
  echo "hb_none switch Dcc DV=stock"
  for v in both none noneall typeonly; do echo "hb_abstract_$v switch Dcc DV=$v"; done
  echo "hb_tensorLeft switch DccReducible"
  for k in P N PN A J PA; do echo "hb_$k switch Dcc KV=$k"; done
  for k in P N A J; do echo "hb_both_$k switch Dcc DV=both KV=$k"; done
  for k in H HP HN W E; do echo "hb_group_$k switch DccGroup KV=$k"; done
  echo "sdt_none switch Sdt"; for k in P H N J W; do echo "sdt_$k switch Sdt KV=$k"; done
  echo "pair_mathlib pair Zero KQ_CAP=1766769 KQ_STOP=1766769"
  for v in direct sameZero inherited; do echo "pair_$v pair Zero KQ_CAP=1766769 KQ_STOP=1766769 KQ_SUBST=$SUB=Alt.$v KQ_SUBST_LATE=1"; done
  echo "requests pair Steps KQ_NOALL=1"
}

case "$1" in
  list) runs; exit;;
  setup) cp ../DccStandaloneNoSorry.lean . && lean -o DccStandaloneNoSorry.olean DccStandaloneNoSorry.lean; exit;;
esac
for name in "$@"; do
  read -r _ kind file settings < <(runs | awk -v n="$name" '$1 == n') || { echo "no run $name"; continue; }
  case $kind in trace) L=$LEAN_TRACE;; switch) L=$LEAN_SWITCH;; pair) L=$LEAN_PAIR;; esac
  env $settings DEFEQ_TRACE="out/$name" KQ_TRACE="out/$name.trace" KQ_LOG="out/$name.txt" LEAN_NUM_THREADS=1 \
    LEAN_PATH="$(dirname "$(dirname "$L")")/lib/lean:.:$LEAN_PATH" \
    "$L" -Dbackward.isDefEq.respectTransparency=false -DmaxSynthPendingDepth=3 -Dwarn.sorry=false -DmaxHeartbeats=0 "$file.lean" > "out/$name.log" 2>&1
  echo "$name: exit $?"
done
