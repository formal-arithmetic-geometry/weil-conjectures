import Direct
import WeilConjectures.SixFunctors.Etale.Derived.Tensor

open Lean Elab Command Meta

private def label (e : Expr) : String :=
  match e.getAppFn with
  | .const n ls => s!"{n}/{e.getAppNumArgs}/{ls}"
  | .proj n i _ => s!"proj:{n}.{i}/{e.getAppNumArgs}"
  | x => s!"{x.ctorName}/{e.getAppNumArgs}"

private partial def collect (e : Expr) (p : Expr → Bool) (acc : Array Expr) : Array Expr :=
  let acc := if p e then acc.push e else acc
  match e with
  | .app f a => collect a p (collect f p acc)
  | .lam _ d b _ | .forallE _ d b _ => collect b p (collect d p acc)
  | .letE _ t v b _ => collect b p (collect v p (collect t p acc))
  | .proj _ _ x | .mdata _ x => collect x p acc
  | _ => acc

private def findAll (e : Expr) (p : Expr → Bool) : Array Expr := collect e p #[]

private def matchHead (n : Name) (arity : Nat) (e : Expr) : Bool :=
  e.getAppFn.isConstOf n && e.getAppNumArgs == arity

private def emit (name : String) (e : Expr) : CommandElabM Unit := do
  IO.FS.writeFile s!"data/{name}.raw" (repr e).pretty
  logInfo m!"[CAPTURE] {name} head={label e} hash={e.hash}"

private partial def openType (e : Expr) : Expr :=
  match e with
  | .forallE _ _ b _ => openType b
  | x => x

private partial def openValue (e : Expr) : Expr :=
  match e with
  | .lam _ _ b _ => openValue b
  | x => x

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some info := env.find? `Round17.directTensorControl
    | throwError "missing direct consumer"
  let .ok checked := Kernel.check env default (info.value! true)
    | throwError "Kernel.check failed"
  let pairs := #[(("direct-checked-type", checked), ("direct-stored-type", info.type))]
  for ((leftName, left), (rightName, right)) in pairs do
    emit leftName left
    emit rightName right
    let roles := #[
      ("source-tensor", `CategoryTheory.MonoidalCategory.curriedTensor, 3),
      ("target-wrapper", `AlgebraicGeometry.Etale.derivedTensor, 2),
      ("mu", `CategoryTheory.Functor.LaxMonoidal.μNatTrans, 8),
      ("mc-d", `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory, 10),
      ("dprime", `CategoryTheory.DerivedMonoidal, 6),
      ("mc-dprime", `CategoryTheory.DerivedMonoidal.instMonoidalCategory, 10),
      ("to-dprime", `CategoryTheory.toDerivedMonoidal, 6)]
    for (role, name, arity) in roles do
      let leftMatches := findAll left (matchHead name arity)
      let rightMatches := findAll right (matchHead name arity)
      logInfo m!"[RAW-COUNT] {role} checked={leftMatches.size} stored={rightMatches.size}"
      if role == "source-tensor" || role == "mu" || role == "mc-d" then
        for i in [0:min leftMatches.size rightMatches.size] do
          let l := leftMatches[i]!
          let r := rightMatches[i]!
          logInfo m!"[RAW-PAIR] {role} index={i} left={label l} right={label r} equal={l == r}"
          if i < 3 then
            emit s!"{role}-{i}-checked" l
            emit s!"{role}-{i}-stored" r
    let sourceLeft := findAll left (matchHead `CategoryTheory.MonoidalCategory.curriedTensor 3)
    let sourceRight := findAll right (matchHead `CategoryTheory.MonoidalCategory.curriedTensor 3)
    emit "k-checked" sourceLeft[1]!.getAppArgs[2]!
    emit "k-stored" sourceRight[1]!.getAppArgs[2]!
  for (role, name) in #[
      ("mc-d-declaration", `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory),
      ("specialized-bridge", `DerivedCategory.instMonoidalCategory),
      ("mc-dprime-declaration", `CategoryTheory.DerivedMonoidal.instMonoidalCategory),
      ("class-provider", `DerivedCategory.hasDerivedMonoidalCategory),
      ("generic-field", `CategoryTheory.Functor.HasDerivedMonoidalCategory.curriedTensor_hasLeftDerivedFunctor₂),
      ("to-dprime-declaration", `CategoryTheory.toDerivedMonoidal)] do
    let some decl := env.find? name | throwError "missing {name}"
    let t := openType decl.type
    let v := openValue (decl.value! true)
    logInfo m!"[DECL] {role} type={label t} value={label v}"
    emit s!"{role}-type" decl.type
    emit s!"{role}-value" (decl.value! true)
    emit s!"{role}-body" v
    for i in [0:v.getAppNumArgs] do
      logInfo m!"[DECL-ARG] {role} index={i} {label v.getAppArgs[i]!}"
  let some wrapped := env.find? `AlgebraicGeometry.Etale.isLeftDerivedFunctor₂_derivedTensor
    | throwError "missing wrapped consumer"
  let .ok wrappedChecked := Kernel.check env default (wrapped.value! true)
    | throwError "wrapped Kernel.check failed"
  emit "wrapped-checked-type" wrappedChecked
  emit "wrapped-stored-type" wrapped.type
  let wrappedLeftTensors := findAll wrappedChecked
    (matchHead `CategoryTheory.MonoidalCategory.curriedTensor 3)
  let wrappedRightTensors := findAll wrapped.type
    (matchHead `CategoryTheory.MonoidalCategory.curriedTensor 3)
  emit "wrapped-k-checked" wrappedLeftTensors[1]!.getAppArgs[2]!
  emit "wrapped-k-stored" wrappedRightTensors[0]!.getAppArgs[2]!
  for (role, name, arity) in #[
      ("source-tensor", `CategoryTheory.MonoidalCategory.curriedTensor, 3),
      ("target-wrapper", `AlgebraicGeometry.Etale.derivedTensor, 2),
      ("mu", `CategoryTheory.Functor.LaxMonoidal.μNatTrans, 8),
      ("mc-d", `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory, 10),
      ("dprime", `CategoryTheory.DerivedMonoidal, 6),
      ("mc-dprime", `CategoryTheory.DerivedMonoidal.instMonoidalCategory, 10),
      ("to-dprime", `CategoryTheory.toDerivedMonoidal, 6)] do
    let left := findAll wrappedChecked (matchHead name arity)
    let right := findAll wrapped.type (matchHead name arity)
    logInfo m!"[WRAPPED-COUNT] {role} checked={left.size} stored={right.size}"
    if role == "source-tensor" then
      for i in [0:left.size] do
        logInfo m!"[WRAPPED-TENSOR] checked ordinal={i} category={label left[i]!.getAppArgs[0]!} instance={label left[i]!.getAppArgs[2]!}"
        emit s!"wrapped-{role}-{i}-checked" left[i]!
      for i in [0:right.size] do
        logInfo m!"[WRAPPED-TENSOR] stored ordinal={i} category={label right[i]!.getAppArgs[0]!} instance={label right[i]!.getAppArgs[2]!}"
        emit s!"wrapped-{role}-{i}-stored" right[i]!
    if role == "mc-d" || role == "target-wrapper" then
      for i in [0:left.size] do
        emit s!"wrapped-{role}-{i}-checked" left[i]!
      for i in [0:right.size] do
        emit s!"wrapped-{role}-{i}-stored" right[i]!
    for i in [0:min left.size right.size] do
      logInfo m!"[WRAPPED-PAIR] {role} index={i} left={label left[i]!} right={label right[i]!} equal={left[i]! == right[i]!}"
      if i < 3 && role != "source-tensor" then
        emit s!"wrapped-{role}-{i}-checked" left[i]!
        emit s!"wrapped-{role}-{i}-stored" right[i]!
