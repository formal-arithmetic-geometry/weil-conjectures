/-
Copyright (c) 2026 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.Closed
public import WeilConjectures.CategoryTheory.Monoidal.Instances.HomotopyCategory
public import WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.KFlat
public import WeilConjectures.CategoryTheory.GrothendieckAbelian.HasColimitsOfSize
public import WeilConjectures.Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import WeilConjectures.Algebra.Homology.HomotopyCategory.Braided
public import WeilConjectures.CategoryTheory.Monoidal.DerivedBraided

/-!

# Shortcut instances for monoidal derived category
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

universe w v u

namespace DerivedCategory

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

local instance : HasColimitsOfSize.{0, 0} C := hasColimitsOfSizeShrink C

variable [HasDerivedCategory.{w} C]

open Lean Elab Command Meta

private partial def r40TypeBody : Expr → Expr
  | .forallE _ _ body _ => r40TypeBody body
  | e => e

private def r40Record (label : String) (stx : Syntax)
    (xs : Array Expr) (baselineK baselineD leftK leftD binderK : Expr) : TermElabM Expr := do
  let e ← Term.elabType stx
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if (← MonadLog.hasErrors) then throwError "C2 elaboration logged errors"
  unless e.getAppNumArgs == 21 do throwError "C2 expected proposition application, got {e.getAppNumArgs} arguments"
  check e
  let d := e.getAppArgs[10]!.getAppArgs[2]!
  let k := e.getAppArgs[11]!.getAppArgs[5]!.getAppArgs[2]!
  let mu := e.getAppArgs[14]!
  logInfo m!"[C2] {label} D={d.getAppFn.constName?} K={k.getAppFn.constName?} mu-K={mu.getAppArgs[2]!.getAppFn.constName?} mu-D={mu.getAppArgs[5]!.getAppFn.constName?} K-eq-mu={k == mu.getAppArgs[2]!} D-eq-mu={d == mu.getAppArgs[5]!}"
  logInfo m!"[C2-EQ] {label} sourceK=baseline:{k == baselineK},left:{k == leftK},binder:{k == binderK}; targetD=baseline:{d == baselineD},left:{d == leftD}; muK=baseline:{mu.getAppArgs[2]! == baselineK},left:{mu.getAppArgs[2]! == leftK}; muD=baseline:{mu.getAppArgs[5]! == baselineD},left:{mu.getAppArgs[5]! == leftD}"
  IO.FS.writeFile s!"../captures/adapter-c2-{label}-prop.raw" (repr e).pretty
  Term.levelMVarToParam (← mkForallFVars xs e)

private def r40Probe (mode : Nat) : CommandElabM Unit := do
  let refEnv ← liftIO <| importModules
    #[{ module := `WeilConjectures.CategoryTheory.Monoidal.Instances.DerivedCategory }] {} 0
  let some info := refEnv.find? `DerivedCategory.isLeftDerivedFunctor₂CurriedTensor
    | throwError "missing baseline adapter declaration"
  let prop := r40TypeBody info.type
  let dRaw := prop.getAppArgs[10]!.getAppArgs[2]!
  let kRaw := prop.getAppArgs[11]!.getAppArgs[5]!.getAppArgs[2]!
  let closed ← runTermElabM fun xs => do
    let d := dRaw.instantiateRev xs
    let k := kRaw.instantiateRev xs
    logInfo m!"[C2] mode={mode} binder-count={xs.size} fixed-D={d.getAppFn.constName?} fixed-K={k.getAppFn.constName?}"
    let mut value := info.value! true
    for x in xs do
      match value with
      | .lam _ _ body _ => value := body.instantiate1 x
      | _ => throwError "baseline adapter value has too few lambdas"
    let bridge := value.getAppArgs[1]!
    let leftProp ← inferType bridge
    let leftD := leftProp.getAppArgs[10]!.getAppArgs[2]!
    let leftK := leftProp.getAppArgs[11]!.getAppArgs[5]!.getAppArgs[2]!
    let binderRawType ← inferType xs[9]!
    let binderType ← instantiateMVars binderRawType
    let binderK := binderType.getAppArgs[4]!
    logInfo m!"[C2] transported left-D={leftD.getAppFn.constName?} left-K={leftK.getAppFn.constName?} binder-K={binderK.getAppFn.constName?} binder-K-args={binderK.getAppNumArgs}"
    if mode == 0 then
      IO.FS.writeFile "../captures/adapter-replay-binder-type-before.raw" (repr binderRawType).pretty
      IO.FS.writeFile "../captures/adapter-replay-binder-type-after.raw" (repr binderType).pretty
      IO.FS.writeFile "../captures/adapter-replay-binder-k.raw" (repr binderK).pretty
      IO.FS.writeFile "../captures/adapter-replay-baseline-k.raw" (repr k).pretty
    match mode with
    | 0 => Term.elabToSyntax (fun _ => pure d) fun ds => do
        let stx ← `(term| ((@curriedTensor (DerivedCategory C) _ $ds).IsLeftDerivedFunctor₂
          (Functor.LaxMonoidal.μNatTrans Qh)
          (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
          (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))))
        r40Record "target-d" stx xs k d leftK leftD binderK
    | 1 => Term.elabToSyntax (fun _ => pure k) fun ks => do
        let stx ← `(term| ((curriedTensor (DerivedCategory C)).IsLeftDerivedFunctor₂
          (@Functor.LaxMonoidal.μNatTrans
            (HomotopyCategory C (ComplexShape.up ℤ)) _ $ks
            (DerivedCategory C) _ _ Qh _)
          (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
          (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))))
        r40Record "mu-k" stx xs k d leftK leftD binderK
    | 2 => Term.elabToSyntax (fun _ => pure d) fun ds => do
        let stx ← `(term| ((curriedTensor (DerivedCategory C)).IsLeftDerivedFunctor₂
          (@Functor.LaxMonoidal.μNatTrans
            (HomotopyCategory C (ComplexShape.up ℤ)) _ _
            (DerivedCategory C) _ $ds Qh _)
          (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
          (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))))
        r40Record "mu-d" stx xs k d leftK leftD binderK
    | 3 => Term.elabToSyntax (fun _ => pure k) fun ks =>
        Term.elabToSyntax (fun _ => pure d) fun ds => do
          let stx ← `(term| ((curriedTensor (DerivedCategory C)).IsLeftDerivedFunctor₂
            (@Functor.LaxMonoidal.μNatTrans
              (HomotopyCategory C (ComplexShape.up ℤ)) _ $ks
              (DerivedCategory C) _ $ds Qh _)
            (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
            (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))))
          r40Record "mu-both" stx xs k d leftK leftD binderK
    | 4 => Term.elabToSyntax (fun _ => pure leftD) fun ds => do
        let stx ← `(term| ((@curriedTensor (DerivedCategory C) _ $ds).IsLeftDerivedFunctor₂
          (Functor.LaxMonoidal.μNatTrans Qh)
          (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
          (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))))
        r40Record "left-target-d" stx xs k d leftK leftD binderK
    | 5 => Term.elabToSyntax (fun _ => pure leftK) fun ks => do
        let stx ← `(term| ((curriedTensor (DerivedCategory C)).IsLeftDerivedFunctor₂
          (@Functor.LaxMonoidal.μNatTrans
            (HomotopyCategory C (ComplexShape.up ℤ)) _ $ks
            (DerivedCategory C) _ _ Qh _)
          (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
          (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))))
        r40Record "left-mu-k" stx xs k d leftK leftD binderK
    | _ => Term.elabToSyntax (fun _ => pure leftD) fun ds => do
        let stx ← `(term| ((curriedTensor (DerivedCategory C)).IsLeftDerivedFunctor₂
          (@Functor.LaxMonoidal.μNatTrans
            (HomotopyCategory C (ComplexShape.up ℤ)) _ _
            (DerivedCategory C) _ $ds Qh _)
          (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
          (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))))
        r40Record "left-mu-d" stx xs k d leftK leftD binderK
  let decl := Declaration.axiomDecl {
    name := Name.mkSimple s!"r40AdapterControl{mode}"
    levelParams := info.levelParams
    type := closed
    isUnsafe := false
  }
  withoutModifyingEnv <| liftCoreM <| addDecl decl
  logInfo m!"[C2-KERNEL] adapter mode={mode} checked"


section

variable [MonoidalCategory C] [MonoidalClosed C] [MonoidalPreadditive C] [BraidedCategory C]
  [Qh.HasDerivedMonoidalCategory (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]

noncomputable instance monoidalCategoryOfMonoidalClosedBraidedCategory :
  MonoidalCategory (DerivedCategory C) := inferInstance

noncomputable instance laxMonoidalQh : (Qh (C := C)).LaxMonoidal := inferInstance

set_option trace.Meta.synthInstance true in
run_cmd r40Probe 0
set_option trace.Meta.synthInstance true in
run_cmd r40Probe 1
set_option trace.Meta.synthInstance true in
run_cmd r40Probe 2
set_option trace.Meta.synthInstance true in
run_cmd r40Probe 3
set_option trace.Meta.synthInstance true in
run_cmd r40Probe 4
set_option trace.Meta.synthInstance true in
run_cmd r40Probe 5
set_option trace.Meta.synthInstance true in
run_cmd r40Probe 6

instance isLeftDerivedFunctor₂CurriedTensor :
  (curriedTensor (DerivedCategory C)).IsLeftDerivedFunctor₂
    (Functor.LaxMonoidal.μNatTrans Qh) (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) := inferInstance

noncomputable instance laxMonoidalQ : (Q (C := C)).LaxMonoidal := inferInstance

end

variable [MonoidalCategory C] [MonoidalClosed C] [MonoidalPreadditive C] [BraidedCategory C]

/-- If `C` is braided and has functorial flat resolutions, K-flat complexes form a left
derivability structure, so `DerivedCategory.monoidalClosed` applies. -/
noncomputable instance monoidalClosed_of_hasFunctorialFlatResolution
    [Abelian.HasFunctorialFlatResolution C] :
    MonoidalClosed (DerivedCategory C) :=
  monoidalClosed C

/-- If `C` is braided and has functorial flat resolutions, the derived tensor product on
`DerivedCategory C` admits a braiding: the braiding of `C`, with the Koszul sign rule on
complexes, descends along K-flat resolutions.

Only the existence of some braiding is recorded, as a `Prop`, so that statements which hold in
any braided monoidal category can be applied to `DerivedCategory C`. The braiding is
`CategoryTheory.DerivedMonoidal.braidedCategory'`, induced by the Koszul braiding of the homotopy
category `HomotopyCategory.braidedCategory`. -/
theorem nonempty_braidedCategory [Abelian.HasFunctorialFlatResolution C] :
    Nonempty (BraidedCategory (DerivedCategory C)) := by
  exact ⟨DerivedMonoidal.braidedCategory' Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))⟩

end DerivedCategory
