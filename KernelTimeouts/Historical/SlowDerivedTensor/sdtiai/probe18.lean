import WeilConjectures.CategoryTheory.DerivedCategory.HasMonoidalDerivedCategory
import WeilConjectures.CategoryTheory.GrothendieckAbelian.Sheaf
import WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.FlatResolution
import WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.TensorColimits
import WeilConjectures.Mathlib.CategoryTheory.Sites.Monoidal
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Defs
import WeilConjectures.CategoryTheory.Monoidal.Instances.CochainComplex
import WeilConjectures.CategoryTheory.Monoidal.Instances.DerivedCategory

open CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry Scheme

universe u' u

namespace Round17

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A]
variable (X : Scheme.{u})
variable [MonoidalClosed A] [Abelian.HasFunctorialFlatResolution A]

noncomputable instance directTensorControl :
    (curriedTensor (DerivedCategory (Sheaf X.smallEtaleTopology A))).IsLeftDerivedFunctor₂
      (Functor.LaxMonoidal.μNatTrans DerivedCategory.Qh)
      (HomotopyCategory.quasiIso (Sheaf X.smallEtaleTopology A) (ComplexShape.up ℤ))
      (HomotopyCategory.quasiIso (Sheaf X.smallEtaleTopology A) (ComplexShape.up ℤ)) :=
  DerivedCategory.isLeftDerivedFunctor₂CurriedTensor (Sheaf X.smallEtaleTopology A)

end Round17

open Lean Elab Command Meta

private def head (e : Expr) : String :=
  match e.getAppFn with
  | .const n ls => s!"{n}/{e.getAppNumArgs}/{ls}"
  | .bvar i => s!"bvar:{i}/{e.getAppNumArgs}"
  | x => s!"{x.ctorName}/{e.getAppNumArgs}"

private partial def walk (e : Expr) (path : String) (f : String → Expr → CommandElabM Unit) :
    CommandElabM Unit := do
  f path e
  match e with
  | .app fn arg =>
    walk fn (path ++ "/fn") f
    walk arg (path ++ "/arg") f
  | .lam _ d b _ | .forallE _ d b _ =>
    walk d (path ++ "/domain") f
    walk b (path ++ "/body") f
  | .letE _ t v b _ =>
    walk t (path ++ "/type") f
    walk v (path ++ "/value") f
    walk b (path ++ "/body") f
  | .proj _ _ x | .mdata _ x => walk x (path ++ "/sub") f
  | _ => pure ()

private def inspect (side : String) (e : Expr) : CommandElabM Unit := do
  walk e "root" fun path x => do
    if x.getAppFn.isConstOf `CategoryTheory.MonoidalCategory.curriedTensor &&
        x.getAppNumArgs == 3 then
      let args := x.getAppArgs
      logInfo m!"[TENSOR] {side} {path} {head x} category={head args[0]!} instance={head args[2]!}"
      logInfo m!"[TENSOR-INSTANCE] {side} {path} {repr args[2]!}"
    if x.getAppFn.isConstOf `CategoryTheory.Functor.LaxMonoidal.μNatTrans &&
        x.getAppNumArgs == 8 then
      let args := x.getAppArgs
      logInfo m!"[MU] {side} {path} {head x} source={head args[2]!} target={head args[5]!} lax={head args[6]!}"
      logInfo m!"[MU-INSTANCE] {side} {path} {repr args[2]!}"

private partial def findSourceTensor? (e : Expr) : Option Expr :=
  if e.getAppFn.isConstOf `CategoryTheory.MonoidalCategory.curriedTensor &&
      e.getAppNumArgs == 3 && e.getAppArgs[0]!.getAppFn.isConstOf `HomotopyCategory then
    some e
  else
    match e with
    | .app f a => (findSourceTensor? f).orElse fun _ => findSourceTensor? a
    | .forallE _ d b _ | .lam _ d b _ =>
      (findSourceTensor? d).orElse fun _ => findSourceTensor? b
    | .letE _ t v b _ =>
      ((findSourceTensor? t).orElse fun _ => findSourceTensor? v).orElse fun _ =>
        findSourceTensor? b
    | .proj _ _ x | .mdata _ x => findSourceTensor? x
    | _ => none

private partial def findMu? (e : Expr) : Option Expr :=
  if e.getAppFn.isConstOf `CategoryTheory.Functor.LaxMonoidal.μNatTrans &&
      e.getAppNumArgs == 8 then some e
  else
    match e with
    | .app f a => (findMu? f).orElse fun _ => findMu? a
    | .forallE _ d b _ | .lam _ d b _ => (findMu? d).orElse fun _ => findMu? b
    | .letE _ t v b _ =>
      ((findMu? t).orElse fun _ => findMu? v).orElse fun _ => findMu? b
    | .proj _ _ x | .mdata _ x => findMu? x
    | _ => none

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some info := env.find? `Round17.directTensorControl
    | throwError "missing direct control"
  let value := info.value! true
  let .ok inferred := Kernel.check env default value
    | throwError "Kernel.check failed"
  logInfo m!"[ROOT] stored_hash={info.type.hash} inferred_hash={inferred.hash} value_hash={value.hash} structural={inferred == info.type}"
  let mut stored := info.type
  let mut checked := inferred
  for i in [0:10] do
    match stored, checked with
    | .forallE n d b _, .forallE n' d' b' _ =>
      logInfo m!"[BINDER] {i} stored={n} checked={n'} domain_equal={d == d'} domain={head d}"
      stored := b
      checked := b'
    | _, _ => throwError "binder mismatch"
  let sargs := stored.getAppArgs
  let cargs := checked.getAppArgs
  logInfo m!"[OUTER] stored={head stored} checked={head checked} stored_args={sargs.size} checked_args={cargs.size}"
  for i in [0:min sargs.size cargs.size] do
    logInfo m!"[OUTER-ARG] {i} equal={sargs[i]! == cargs[i]!} stored={head sargs[i]!} checked={head cargs[i]!}"
  let some st := findSourceTensor? info.type | throwError "stored source tensor missing"
  let some ct := findSourceTensor? inferred | throwError "checked source tensor missing"
  let sk := st.getAppArgs[2]!
  let ck := ct.getAppArgs[2]!
  let sa := sk.getAppArgs
  let ca := ck.getAppArgs
  logInfo m!"[K-PAIR] stored={head sk} checked={head ck} equal={sk == ck}"
  let some sm := findMu? info.type | throwError "stored mu missing"
  let some cm := findMu? inferred | throwError "checked mu missing"
  logInfo m!"[MU-K-MATCH] stored={sk == sm.getAppArgs[2]!} checked={ck == cm.getAppArgs[2]!}"
  let some shortInfo := env.find? `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures
    | throwError "shortcut declaration missing"
  let .const _ slevels := sk.getAppFn | throwError "stored K head"
  let .const _ clevels := ck.getAppFn | throwError "checked K head"
  let mut stype := shortInfo.type.instantiateLevelParams shortInfo.levelParams slevels
  let mut ctype := shortInfo.type.instantiateLevelParams shortInfo.levelParams clevels
  for i in [0:8] do
    match stype, ctype with
    | .forallE n sd sb _, .forallE n' cd cb _ =>
      logInfo m!"[K-ARG] {i} binder={n}/{n'} equal={sa[i]! == ca[i]!} stored={head sa[i]!} checked={head ca[i]!} domain_equal={sd == cd} stored_type={head sd} checked_type={head cd}"
      logInfo m!"[K-ARG-STORED] {i} {repr sa[i]!}"
      logInfo m!"[K-ARG-CHECKED] {i} {repr ca[i]!}"
      stype := sb.instantiate1 sa[i]!
      ctype := cb.instantiate1 ca[i]!
    | _, _ => throwError "shortcut binder mismatch"
