import WeilConjectures.SixFunctors.Etale.Derived.Tensor

open Lean Elab Command Meta

private partial def paths (e : Expr) (target : Name) (path : String := "root") : Array String :=
  let here := match e with
    | .const n _ => if n == target then #[path] else #[]
    | _ => #[]
  here ++ match e with
  | .app f a => paths f target (path ++ "/fn") ++ paths a target (path ++ "/arg")
  | .lam _ d b _ | .forallE _ d b _ =>
    paths d target (path ++ "/domain") ++ paths b target (path ++ "/body")
  | .letE _ t v b _ =>
    paths t target (path ++ "/type") ++ paths v target (path ++ "/value") ++
      paths b target (path ++ "/body")
  | .proj _ _ x | .mdata _ x => paths x target (path ++ "/sub")
  | _ => #[]

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let targets : Array (String × Name) := #[
    ("Dprime", `CategoryTheory.DerivedMonoidal),
    ("toDprime", `CategoryTheory.toDerivedMonoidal),
    ("MCDprime", `CategoryTheory.DerivedMonoidal.instMonoidalCategory),
    ("MCD", `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory),
    ("MCKshortcut", `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures),
    ("MCKcanonical", `HomotopyCategory.MonoidalCategory.instMonoidalCategory),
    ("mu", `CategoryTheory.Functor.LaxMonoidal.μNatTrans),
    ("curriedTensor", `CategoryTheory.MonoidalCategory.curriedTensor),
    ("comp", `CategoryTheory.Functor.comp),
    ("uncurry", `CategoryTheory.Functor.uncurry)]
  let some consumer := env.find? `AlgebraicGeometry.Etale.isLeftDerivedFunctor₂_derivedTensor
    | throwError "missing consumer"
  let .ok inferred := Kernel.check env default (consumer.value! true)
    | throwError "Kernel.check failed"
  let exprs : Array (String × Expr) := #[
    ("consumer.expected", consumer.type),
    ("consumer.inferred", inferred),
    ("consumer.value", consumer.value! true)]
  let mut exprs := exprs
  for (label, n) in #[
      ("target-provider.value", `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory),
      ("target-bridge.value", `DerivedCategory.instMonoidalCategory),
      ("target-bridge.aux1.value", `DerivedCategory.instMonoidalCategory._aux_1),
      ("target-bridge.aux3.value", `DerivedCategory.instMonoidalCategory._aux_3),
      ("target-bridge.aux5.value", `DerivedCategory.instMonoidalCategory._aux_5),
      ("class-provider.value", `DerivedCategory.hasDerivedMonoidalCategory),
      ("generic-bridge.type", `DerivedCategory.instIsLeftDerivedFunctor₂HomotopyCategoryIntUpCurriedTensorμNatTransQhQuasiIso),
      ("generic-bridge.value", `DerivedCategory.instIsLeftDerivedFunctor₂HomotopyCategoryIntUpCurriedTensorμNatTransQhQuasiIso),
      ("Dprime-provider.value", `CategoryTheory.DerivedMonoidal.instMonoidalCategory),
      ("K-shortcut.value", `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures),
      ("K-canonical.value", `HomotopyCategory.MonoidalCategory.instMonoidalCategory),
      ("generic-field.type", `CategoryTheory.Functor.HasDerivedMonoidalCategory.curriedTensor_hasLeftDerivedFunctor₂)] do
    if let some info := env.find? n then
      let e := if label.endsWith "value" then info.value! true else info.type
      exprs := exprs.push (label, e)
  for (label, e) in exprs do
    for (tag, n) in targets do
      let found := paths e n
      logInfo m!"[PATH-COUNT] {label} {tag} {found.size}"
      for i in [0:found.size] do
        logInfo m!"[PATH] {label} {tag} {found[i]!}"
