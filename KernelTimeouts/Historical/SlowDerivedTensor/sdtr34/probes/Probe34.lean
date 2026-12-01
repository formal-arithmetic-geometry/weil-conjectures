import Direct

open Lean Elab Command Meta

private def head (e : Expr) : String :=
  match e.getAppFn with
  | .const n ls => s!"{n}/{e.getAppNumArgs}/{ls}"
  | .proj n i _ => s!"proj:{n}.{i}/{e.getAppNumArgs}"
  | x => s!"{x.ctorName}/{e.getAppNumArgs}"

private def save (name : String) (e : Expr) : CommandElabM Unit := do
  IO.FS.writeFile s!"data/{name}.raw" (repr e).pretty
  logInfo m!"[SAVE] {name} {head e} hash={e.hash}"

private partial def findAll (e : Expr) (n : Name) (arity : Nat) : Array Expr := Id.run do
  let mut found := #[]
  if e.getAppFn.isConstOf n && e.getAppNumArgs == arity then found := found.push e
  match e with
  | .app f a => found := found ++ findAll f n arity ++ findAll a n arity
  | .lam _ d b _ | .forallE _ d b _ =>
    found := found ++ findAll d n arity ++ findAll b n arity
  | .letE _ t v b _ =>
    found := found ++ findAll t n arity ++ findAll v n arity ++ findAll b n arity
  | .proj _ _ x | .mdata _ x => found := found ++ findAll x n arity
  | _ => pure ()
  return found

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some info := env.find? `Round17.directTensorControl
    | throwError "missing direct consumer"
  let value := info.value! true
  let metaType ← liftTermElabM <| inferType value
  let .ok kernelType := Kernel.check env default value
    | throwError "Kernel.check failed"
  save "A-expected" info.type
  save "A-proof" value
  save "A-meta-inferred" metaType
  save "A-kernel-inferred" kernelType
  logInfo m!"[ROOT] meta=kernel:{metaType == kernelType} meta=expected:{metaType == info.type} kernel=expected:{kernelType == info.type}"
  let mut expected := info.type
  let mut inferred := kernelType
  for i in [0:10] do
    match expected, inferred with
    | .forallE n d b bi, .forallE n' d' b' bi' =>
      save s!"A-binder-{i}-expected" d
      save s!"A-binder-{i}-inferred" d'
      logInfo m!"[BINDER] {i} expected={n}/{repr bi} inferred={n'}/{repr bi'} equal={d == d'} head={head d}"
      expected := b
      inferred := b'
    | _, _ => throwError "binder mismatch {i}"
  save "A-body-expected" expected
  save "A-body-inferred" inferred
  let ea := expected.getAppArgs
  let ia := inferred.getAppArgs
  logInfo m!"[BODY] expected={head expected} inferred={head inferred} args={ea.size}/{ia.size}"
  for i in [0:min ea.size ia.size] do
    save s!"A-arg-{i}-expected" ea[i]!
    save s!"A-arg-{i}-inferred" ia[i]!
    logInfo m!"[ARG] {i} equal={ea[i]! == ia[i]!} expected={head ea[i]!} inferred={head ia[i]!}"
  for (role, name, arity) in #[
      ("tensor", `CategoryTheory.MonoidalCategory.curriedTensor, 3),
      ("mu", `CategoryTheory.Functor.LaxMonoidal.μNatTrans, 8),
      ("mcd", `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory, 10),
      ("k-shortcut", `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures, 8),
      ("k-canonical", `HomotopyCategory.MonoidalCategory.instMonoidalCategory, 19),
      ("dprime", `CategoryTheory.DerivedMonoidal, 6),
      ("mcdprime", `CategoryTheory.DerivedMonoidal.instMonoidalCategory, 10),
      ("to-dprime", `CategoryTheory.toDerivedMonoidal, 6)] do
    let left := findAll kernelType name arity
    let right := findAll info.type name arity
    logInfo m!"[OCC] {role} inferred={left.size} expected={right.size}"
    for i in [0:left.size] do save s!"A-{role}-{i}-inferred" left[i]!
    for i in [0:right.size] do save s!"A-{role}-{i}-expected" right[i]!
