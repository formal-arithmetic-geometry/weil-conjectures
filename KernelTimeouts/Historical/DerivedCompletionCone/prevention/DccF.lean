import WeilConjectures.CategoryTheory.DerivedCategory.Complete.Defs

open CategoryTheory Limits MonoidalCategory Opposite

universe w v' u' u

namespace Fix
universe v₁ u₁
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]

/-- The group of maps of a full subcategory, as a definition of its own. -/
@[implicit_reducible]
def homGroup (Z : ObjectProperty C) (P Q : Z.FullSubcategory) : AddCommGroup (P ⟶ Q) :=
  { zero := Z.homMk 0
    __ := InducedCategory.homEquiv.addCommGroup }

@[implicit_reducible]
def fullSubcategory (Z : ObjectProperty C) : Preadditive Z.FullSubcategory where
  homGroup P Q := homGroup Z P Q
  add_comp _ _ _ _ _ _ := by ext; apply Preadditive.add_comp
  comp_add _ _ _ _ _ _ := by ext; apply Preadditive.comp_add

example (Z : ObjectProperty C) : fullSubcategory Z = Preadditive.fullSubcategory Z := rfl
end Fix

namespace FixE
universe v₁ u₁
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]

/-- The same group with every field written out, without `Function.Injective.addGroup`. -/
@[implicit_reducible]
def fullSubcategory (Z : ObjectProperty C) : Preadditive Z.FullSubcategory where
  homGroup P Q :=
    { zero := Z.homMk 0
      add f g := Z.homMk (f.hom + g.hom)
      neg f := Z.homMk (-f.hom)
      sub f g := Z.homMk (f.hom - g.hom)
      nsmul n f := Z.homMk (n • f.hom)
      zsmul n f := Z.homMk (n • f.hom)
      add_assoc f g h := by ext; exact add_assoc _ _ _
      zero_add f := by ext; exact zero_add _
      add_zero f := by ext; exact add_zero _
      add_comm f g := by ext; exact add_comm _ _
      neg_add_cancel f := by ext; exact neg_add_cancel _
      sub_eq_add_neg f g := by ext; exact sub_eq_add_neg _ _
      nsmul_zero f := by ext; exact zero_nsmul _
      nsmul_succ n f := by ext; exact succ_nsmul _ _
      zsmul_zero' f := by ext; exact zero_zsmul _
      zsmul_succ' n f := by ext; exact SubNegMonoid.zsmul_succ' _ _
      zsmul_neg' n f := by ext; exact SubNegMonoid.zsmul_neg' _ _ }
  add_comp _ _ _ _ _ _ := by ext; apply Preadditive.add_comp
  comp_add _ _ _ _ _ _ := by ext; apply Preadditive.comp_add

example (Z : ObjectProperty C) : fullSubcategory Z = Preadditive.fullSubcategory Z := rfl
end FixE


open Lean Meta in
run_meta logInfo m!"levels {(← getConstInfo ``Fix.fullSubcategory).levelParams} {(← getConstInfo ``FixE.fullSubcategory).levelParams} {(← getConstInfo ``CategoryTheory.Preadditive.fullSubcategory).levelParams}"

namespace HistoricalR2

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) {R : Type (u + 1)} [CommRing R] (I : Ideal R)

set_option debug.skipKernelTC true in
noncomputable def realInlineCone
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    Cone (DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K) :=
  ((tensorLeft K).mapCone (DerivedCategory.quotPowCone J I)).extend (ρ_ K).inv

end HistoricalR2

open Lean Meta Elab Command

/-- Replace the auxiliary theorems that proof abstraction created by their proofs. -/
def unabstract (env : Environment) (all : Bool) (e : Expr) : Expr :=
  e.replace fun s =>
    match s.getAppFn with
    | .const n ls =>
      if s.isApp || s.isConst then
        if (`HistoricalR2.realInlineCone).isPrefixOf n || (all && n.isInternalDetail && (n.toString.splitOn "_proof_").length > 1) then
          match env.find? n with
          | some (.thmInfo t) => some ((t.value.instantiateLevelParams t.levelParams ls).beta (s.getAppArgs.map id))
          | _ => none
        else none
      else none
    | _ => none

def auxNames (e : Expr) : List Name :=
  (e.getUsedConstants.filter fun n => (n.toString.splitOn "_proof_").length > 1).toList

run_meta do
  let env ← getEnv
  let some (ConstantInfo.defnInfo d) := env.find? `HistoricalR2.realInlineCone | throwError "no decl"
  let variant := (← IO.getEnv "DV").getD "stock"
  logInfo m!"aux in value {auxNames d.value}; in type {auxNames d.type}"
  let raw := unabstract env false d.value
  let (type, value) ← match variant with
    | "stock" => pure (d.type, d.value)
    | "both" => pure (← withDeclNameForAuxNaming `HistoricalR2.realInlineCone (Meta.abstractNestedProofs d.type), d.value)
    | "none" => pure (d.type, raw)
    | "noneall" => pure (d.type, unabstract env true (unabstract env true raw))
    | "typeonly" => pure (← withDeclNameForAuxNaming `HistoricalR2.realInlineCone (Meta.abstractNestedProofs d.type), raw)
    | _ => throwError "variant"
  logInfo m!"after: value {auxNames value}; type {auxNames type}"
  let env ← getEnv
  let t0 ← IO.getNumHeartbeats
  let m0 ← IO.monoNanosNow
  let r := env.toKernelEnv.addDeclCore 0 100000 (Declaration.defnDecl { d with name := `Fresh.copy, type, value }) none
  let ok := match r with | .ok _ => "ok" | .error _ => "FAIL"
  let m1 ← IO.monoNanosNow
  let t1 ← IO.getNumHeartbeats
  logInfo m!"ROW {variant} {ok} HB={t1 - t0} ms={(m1 - m0) / 1000000}"
