import WeilConjectures.SixFunctors.Etale.Derived.Tensor

open Lean Elab Command Meta

private def head (e : Expr) : String :=
  match e.getAppFn with
  | .const n ls => s!"{n}/{e.getAppNumArgs}/{ls}"
  | .proj n i _ => s!"proj:{n}.{i}/{e.getAppNumArgs}"
  | x => s!"{x.ctorName}/{e.getAppNumArgs}"

private partial def occurrences (e : Expr) (n : Name) : Nat :=
  let here := match e with | .const m _ => if m == n then 1 else 0 | _ => 0
  here + match e with
  | .app f a => occurrences f n + occurrences a n
  | .lam _ d b _ | .forallE _ d b _ => occurrences d n + occurrences b n
  | .letE _ t v b _ => occurrences t n + occurrences v n + occurrences b n
  | .proj _ _ x | .mdata _ x => occurrences x n
  | _ => 0

private partial def diffPath (a b : Expr) (path : String := "root") : String :=
  if a == b then "equal" else
  match a, b with
  | .app f x, .app g y =>
    if f != g then diffPath f g (path ++ "/fn") else diffPath x y (path ++ "/arg")
  | .forallE _ d v _, .forallE _ e w _ =>
    if d != e then diffPath d e (path ++ "/domain") else diffPath v w (path ++ "/body")
  | .lam _ d v _, .lam _ e w _ =>
    if d != e then diffPath d e (path ++ "/domain") else diffPath v w (path ++ "/body")
  | _, _ => path ++ " (" ++ head a ++ " vs " ++ head b ++ ")"

private def names : Array (String × Name) := #[
  ("Dprime", `CategoryTheory.DerivedMonoidal),
  ("toDprime", `CategoryTheory.toDerivedMonoidal),
  ("MCDprime", `CategoryTheory.DerivedMonoidal.instMonoidalCategory),
  ("MCD", `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory),
  ("MCKshortcut", `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures),
  ("MCKcanonical", `HomotopyCategory.MonoidalCategory.instMonoidalCategory),
  ("mu", `CategoryTheory.Functor.LaxMonoidal.μNatTrans)]

private def inventory (label : String) (e : Expr) : MetaM Unit := do
  let counts := names.map fun (s, n) => s!"{s}={occurrences e n}"
  logInfo m!"[OCC] {label} {String.intercalate " " counts.toList}"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some info := env.find? `AlgebraicGeometry.Etale.isLeftDerivedFunctor₂_derivedTensor
    | throwError "missing consumer"
  let value := info.value! true
  let checked := Kernel.check env default value
  let .ok kernelTy := checked | throwError "Kernel.check failed"
  liftTermElabM do
    let metaTy ← inferType value
    for (label, e) in #[("expected", info.type), ("meta", metaTy),
        ("kernel", kernelTy), ("value", value)] do
      IO.FS.writeFile s!"../results/ocr-{label}.raw" (repr e).pretty
      logInfo m!"[ROOT] {label} head={head e} size={e.sizeWithoutSharing}"
      inventory label e
    logInfo m!"[ROOT] meta=kernel {metaTy == kernelTy} expected=kernel {info.type == kernelTy}"
    let rec compare (a b : Expr) (remaining : Nat) : MetaM Unit := do
      if remaining == 0 then
        let aa := a.getAppArgs
        let bb := b.getAppArgs
        logInfo m!"[BODY] expected={head a} checked={head b} args={aa.size}/{bb.size}"
        for (side, e) in #[("expected", a), ("checked", b)] do
          if let some u ← unfoldDefinition? e then
            logInfo m!"[BODY-UNFOLD] {side} {head u}"
            for j in [0:u.getAppNumArgs] do
              let z := u.getAppArgs[j]!
              logInfo m!"[BODY-UNFOLD-SPINE] {side}.{j} {head z} size={z.sizeWithoutSharing}"
        for i in [0:aa.size] do
          let x := aa[i]!
          let y := bb[i]!
          IO.FS.writeFile s!"../results/ocr-arg{i}-expected.raw" (repr x).pretty
          IO.FS.writeFile s!"../results/ocr-arg{i}-checked.raw" (repr y).pretty
        for i in [0:aa.size] do
          let x := aa[i]!
          let y := bb[i]!
          let xt ← inferType x
          let yt ← inferType y
          let state ← saveState
          let start ← IO.monoMsNow
          let metaEq ← isDefEq x y
          let stop ← IO.monoMsNow
          restoreState state
          let kstart ← IO.monoMsNow
          let kernelEq := Kernel.isDefEq env (← getLCtx) x y
          let kstop ← IO.monoMsNow
          let kres := match kernelEq with | .ok v => s!"{v}" | .error _ => "error"
          logInfo m!"[ARG] {i} expected={head x} checked={head y} structural={x == y} meta={metaEq} metaMs={stop-start} kernel={kres} kernelMs={kstop-kstart} diff={diffPath x y}"
          logInfo m!"[ARGTYPE] {i} expected={head xt} checked={head yt} structural={xt == yt}"
          inventory s!"arg{i}.expected" x
          inventory s!"arg{i}.checked" y
          if i == 10 || i == 14 then
            for (side, e) in #[("expected", x), ("checked", y)] do
              for j in [0:e.getAppNumArgs] do
                let a := e.getAppArgs[j]!
                logInfo m!"[NESTED] arg{i}.{side}.{j} {head a} size={a.sizeWithoutSharing}"
            if let some unfolded ← unfoldDefinition? x then
              IO.FS.writeFile s!"../results/ocr-arg{i}-expected-unfolded.raw" (repr unfolded).pretty
              logInfo m!"[UNFOLD] arg{i}.expected {head unfolded} structuralToChecked={unfolded == y}"
              for j in [0:unfolded.getAppNumArgs] do
                let a := unfolded.getAppArgs[j]!
                logInfo m!"[UNFOLD-SPINE] arg{i}.expected.{j} {head a} size={a.sizeWithoutSharing}"
              inventory s!"arg{i}.expected.unfolded" unfolded
      else
        match a, b with
        | .forallE n d ab _, .forallE _ e bb _ =>
          logInfo m!"[BINDER] {10-remaining} {n} structural={d == e}"
          withLocalDeclD n d fun x => compare (ab.instantiate1 x) (bb.instantiate1 x) (remaining-1)
        | _, _ => throwError "binder shape mismatch"
    compare info.type kernelTy 10
