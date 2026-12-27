import WeilConjectures.CategoryTheory.DerivedCategory.Complete.Defs

open CategoryTheory Limits MonoidalCategory Opposite

universe w v' u' u

-- the old instances are not used any more
attribute [-instance] DerivedCategory.instMonoidalCategory_weilConjectures
  DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory
  instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures
  HomotopyCategory.MonoidalCategory.instMonoidalCategory

namespace Cls
section
variable (A : Type u') [Category.{v'} A] [Abelian A] [MonoidalCategory A] [MonoidalPreadditive A]

/-- Everything that is needed to tensor complexes. -/
class HasComplexTensor : Prop where
  [hasTensor : ∀ (X₁ X₂ : GradedObject ℤ A), X₁.HasTensor X₂]
  [preserves₁ : ∀ (X₁ : A), PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).obj X₁)]
  [preserves₂ : ∀ (X₂ : A), PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).flip.obj X₂)]
  [hasTensor₄ : ∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ A), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [good₁₂ : ∀ (X₁ X₂ X₃ : GradedObject ℤ A), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [good₂₃ : ∀ (X₁ X₂ X₃ : GradedObject ℤ A), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- The only instance on the homotopy category. -/
noncomputable instance monoidalK [h : HasComplexTensor A] :
    MonoidalCategory (HomotopyCategory A (ComplexShape.up ℤ)) :=
  haveI := h.hasTensor; haveI := h.preserves₁; haveI := h.preserves₂
  haveI := h.hasTensor₄; haveI := h.good₁₂; haveI := h.good₂₃
  HomotopyCategory.MonoidalCategory.instMonoidalCategory A (ComplexShape.up ℤ)

/-- Everything that is needed for the derived tensor product. -/
class HasDerivedTensor [HasDerivedCategory.{w} A] : Prop extends HasComplexTensor A where
  derived : DerivedCategory.Qh.HasDerivedMonoidalCategory (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))

attribute [instance] HasDerivedTensor.derived

/-- The only instance on the derived category. -/
noncomputable instance monoidalD [HasDerivedCategory.{w} A] [HasDerivedTensor.{w} A] :
    MonoidalCategory (DerivedCategory A) :=
  inferInstanceAs (MonoidalCategory (DerivedMonoidal DerivedCategory.Qh
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))))

instance [HasColimitsOfSize.{0, 0} A] [MonoidalClosed A] [BraidedCategory A] : HasComplexTensor A where

instance [HasDerivedCategory.{w} A] [IsGrothendieckAbelian.{v'} A] [HasColimitsOfSize.{0, 0} A] [MonoidalClosed A] [BraidedCategory A]
    [Abelian.HasFunctorialFlatResolution A] : HasDerivedTensor.{w} A where
  derived := sorry
end
end Cls

namespace HistoricalR2

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) {R : Type (u + 1)} [CommRing R] (I : Ideal R)

noncomputable def eps : 𝟙_ (DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) ⟶
    (DerivedCategory.singleFunctor (Sheaf J (ModuleCat.{u + 1} R)) 0).obj (Sheaf.quotPowCone J I).pt := sorry

set_option debug.skipKernelTC true in
noncomputable def quotPowCone : Cone (DerivedCategory.quotPowFunctor J I) :=
  ((DerivedCategory.singleFunctor _ 0).mapCone (Sheaf.quotPowCone J I)).extend (eps J I)

set_option debug.skipKernelTC true in
noncomputable def realInlineCone (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    Cone (DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K) :=
  ((tensorLeft K).mapCone (quotPowCone J I)).extend (ρ_ K).inv

end HistoricalR2

namespace SDT
variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) {R : Type (u + 1)} [CommRing R]

set_option debug.skipKernelTC true in
theorem probe (K L : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    @tensorObj (DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) _ inferInstance K L =
    @tensorObj (DerivedMonoidal DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Sheaf J (ModuleCat.{u + 1} R)) (ComplexShape.up ℤ))) _ inferInstance K L := rfl
end SDT

open Lean Meta

@[extern "lean_kq_last"] opaque kqLast (n : Nat) : Nat × Nat
@[extern "lean_kq_captured"] opaque kqCaptured (u : Unit) : Option (Expr × Expr × LocalContext)
@[extern "lean_kq_seq"] opaque kqSeq (env : Environment) (lctx : LocalContext) (warm first : Bool)
  (a b c d : Expr) : Except Kernel.Exception Bool

def outLn {m : Type → Type} [Monad m] [MonadLiftT IO m] (t : String) : m Unit := do
  let p := ((← (IO.getEnv "KQ_LOG" : IO _)).getD "/dev/null")
  (do let h ← IO.FS.Handle.mk p .append; h.putStrLn t : IO Unit)

/-- Replace the abstracted proof `realInlineCone._proof_i` by its body. -/
def unabs (env : Environment) (is : List String) (e : Expr) : Expr :=
  e.replace fun s => match s.getAppFn with
    | .const n ls =>
      if (`HistoricalR2.realInlineCone).isPrefixOf n && is.any (fun i => n.toString.endsWith ("_proof_" ++ i)) then
        match env.find? n with
        | some (.thmInfo t) =>
          let as := s.getAppArgs
          if as.size ≥ t.value.getNumHeadLambdas then some ((t.value.instantiateLevelParams t.levelParams ls).beta as) else none
        | _ => none
      else none
    | _ => none

def head (e : Expr) : String := match e.getAppFn with
  | .const n _ => s!"{n}/{e.getAppNumArgs}" | .fvar _ => "fvar" | .proj n i _ => s!"proj {n}.{i}" | .lam .. => "fun" | .forallE .. => "forall" | _ => "?"

/-- Positions of the first occurrence of an abstracted proof, as a path of heads and argument indices. -/
partial def pathTo (sfx : String) (e : Expr) : Option (List String) :=
  if (e.find? fun x => x.isConst && (`HistoricalR2.realInlineCone).isPrefixOf x.constName! && x.constName!.toString.endsWith sfx).isNone then none else
  match e with
  | .const n _ => some [n.toString]
  | .app .. =>
    let as := e.getAppArgs
    match pathTo sfx e.getAppFn with
    | some p => some p
    | none => Id.run do
      for h : i in [0:as.size] do
        if let some p := pathTo sfx as[i] then return some (s!"{head e}[{i}]" :: p)
      return none
  | .lam _ t b _ | .forallE _ t b _ => (pathTo sfx t).map ("binder type" :: ·) <|> (pathTo sfx b).map ("body" :: ·)
  | .letE _ t v b _ => (pathTo sfx t).map ("let type" :: ·) <|> (pathTo sfx v).map ("let value" :: ·) <|> pathTo sfx b
  | .mdata _ b => pathTo sfx b
  | .proj s i b => (pathTo sfx b).map (s!"proj {s}.{i}" :: ·)
  | _ => none

def countOcc (sfx : String) (e : Expr) : Nat := Id.run do
  let mut n := 0
  for c in e.getUsedConstants do if (`HistoricalR2.realInlineCone).isPrefixOf c && c.toString.endsWith sfx then n := n + 1
  return n

run_meta do
  let env ← getEnv
  let w := (← IO.getEnv "KQ_WHAT").getD "dcc"
  if w == "info" then
    for c in env.constants.map₂.toList do
      if (`HistoricalR2.realInlineCone).isPrefixOf c.1 then
        let v := match c.2 with | .thmInfo t => some t.value | _ => none
        outLn s!"== {c.1} : {← ppExpr c.2.type}"
        if let some v := v then outLn s!"   := {← ppExpr v}"
  else if w == "dcc" then
    let some (ConstantInfo.defnInfo d) := env.find? `HistoricalR2.realInlineCone | throwError "no decl"
    let .ok ty := Lean.Kernel.check env {} d.value | throwError "check"
    match Lean.Kernel.isDefEq env {} ty d.type with
    | .ok b => outLn s!"RESULT {b}"
    | .error _ => outLn "RESULT error"
  else
    let some ci := env.find? `SDT.probe | throwError "none"
    forallTelescope ci.type fun _ t => do
      let some (_, a, b) := t.eq? | throwError "eq"
      match Lean.Kernel.isDefEq env (← getLCtx) a b with
      | .ok b => outLn s!"RESULT {b}"
      | .error _ => outLn "RESULT error"
