import Direct

open Lean Elab Command Meta

private def head (e : Expr) : String :=
  match e.getAppFn with
  | .const n ls => s!"{n}/{e.getAppNumArgs}/{ls}"
  | .bvar i => s!"bvar:{i}"
  | x => s!"{x.ctorName}/{e.getAppNumArgs}"

private partial def walk (e : Expr) (path : String) (target : Name) : Array String :=
  (if e.getAppFn.isConstOf target then #[path] else #[]) ++
  match e with
  | .app f a => walk f (path ++ "/fn") target ++ walk a (path ++ "/arg") target
  | .lam _ d b _ | .forallE _ d b _ =>
    walk d (path ++ "/domain") target ++ walk b (path ++ "/body") target
  | .letE _ t v b _ =>
    walk t (path ++ "/type") target ++ walk v (path ++ "/value") target ++
      walk b (path ++ "/body") target
  | .proj _ _ x | .mdata _ x => walk x (path ++ "/sub") target
  | _ => #[]

private partial def peel (e : Expr) : Nat × Expr :=
  match e with
  | .forallE _ _ b _ | .lam _ _ b _ =>
    let (n, body) := peel b
    (n+1, body)
  | _ => (0, e)

private def audit (env : Environment) (label : String) (name : Name) : CommandElabM Unit := do
  let some info := env.find? name | throwError "missing {name}"
  let value := info.value! true
  let (tb, ty) := peel info.type
  let (vb, val) := peel value
  logInfo m!"[DECL] {label} {name} typeBinders={tb} valueBinders={vb} typeBody={head ty} valueBody={head val} typeHash={info.type.hash} valueHash={value.hash}"
  IO.FS.writeFile ("r36-provider-" ++ label ++ "-type.raw") (repr info.type).pretty
  IO.FS.writeFile ("r36-provider-" ++ label ++ "-value.raw") (repr value).pretty
  for (tag, target) in #[
      ("canonical", `HomotopyCategory.MonoidalCategory.instMonoidalCategory),
      ("shortcut", `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures),
      ("ofBifunctor", `CategoryTheory.MonoidalCategory.ofBifunctor),
      ("hasTensor", `GradedObject.HasTensor),
      ("rightCancel", `IsRightCancelAdd),
      ("field", `CategoryTheory.Functor.HasDerivedMonoidalCategory.curriedTensor_hasLeftDerivedFunctor₂),
      ("curriedTensor", `CategoryTheory.MonoidalCategory.curriedTensor)] do
    let tp := walk info.type "type" target
    let vp := walk value "value" target
    logInfo m!"[PATHS] {label} {tag} type={tp.size} value={vp.size}"
    for p in tp do logInfo m!"[PATH] {label} {tag} {p}"
    for p in vp do logInfo m!"[PATH] {label} {tag} {p}"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for (label, name) in #[
      ("direct", `Round17.directTensorControl),
      ("adapter", `DerivedCategory.isLeftDerivedFunctor₂CurriedTensor),
      ("generic-bridge", `DerivedCategory.instIsLeftDerivedFunctor₂HomotopyCategoryIntUpCurriedTensorμNatTransQhQuasiIso),
      ("class-provider", `DerivedCategory.hasDerivedMonoidalCategory),
      ("target-bridge", `DerivedCategory.instMonoidalCategory),
      ("k-canonical", `HomotopyCategory.MonoidalCategory.instMonoidalCategory),
      ("k-shortcut", `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures)] do
    audit env label name
