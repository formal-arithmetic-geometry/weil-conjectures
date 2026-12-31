import DccStandaloneNoSorry

open CategoryTheory Limits MonoidalCategory Opposite

universe w v' u' u

namespace HistoricalR2

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) {R : Type (u + 1)} [CommRing R] (I : Ideal R)

set_option debug.skipKernelTC true in
noncomputable def realInlineCone
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    Cone (DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K) :=
  ((tensorLeft K).mapCone (DerivedCategory.quotPowCone J I)).extend (ρ_ K).inv

end HistoricalR2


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

namespace Alt
open CategoryTheory
variable {C : Type*} [Category* C] [Preadditive C]

/-- The group transported along `homEquiv`, nothing replaced. -/
@[implicit_reducible] def inherited (Z : ObjectProperty C) : Preadditive Z.FullSubcategory where
  homGroup P Q := InducedCategory.homEquiv.addCommGroup
  add_comp _ _ _ _ _ _ := by ext; apply Preadditive.add_comp
  comp_add _ _ _ _ _ _ := by ext; apply Preadditive.comp_add

/-- `zero` is replaced by the zero that the transported group already has. -/
@[implicit_reducible] def sameZero (Z : ObjectProperty C) : Preadditive Z.FullSubcategory where
  homGroup P Q := {
      zero := (InducedCategory.homEquiv.addCommGroup : AddCommGroup (P ⟶ Q)).toAddGroup.toSubNegMonoid.toAddMonoid.toZero.zero
      __ := (InducedCategory.homEquiv.addCommGroup : AddCommGroup (P ⟶ Q)) }
  add_comp _ _ _ _ _ _ := by ext; apply Preadditive.add_comp
  comp_add _ _ _ _ _ _ := by ext; apply Preadditive.comp_add

/-- All operations are written with `homMk`; nothing is inherited. -/
@[implicit_reducible] def direct (Z : ObjectProperty C) : Preadditive Z.FullSubcategory where
  homGroup P Q := {
      add f g := Z.homMk (f.hom + g.hom)
      zero := Z.homMk 0
      neg f := Z.homMk (-f.hom)
      sub f g := Z.homMk (f.hom - g.hom)
      nsmul n f := Z.homMk (n • f.hom)
      zsmul n f := Z.homMk (n • f.hom)
      add_assoc _ _ _ := by ext; exact add_assoc _ _ _
      zero_add _ := by ext; exact zero_add _
      add_zero _ := by ext; exact add_zero _
      add_comm _ _ := by ext; exact add_comm _ _
      neg_add_cancel _ := by ext; exact neg_add_cancel _
      sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
      nsmul_zero _ := by ext; exact zero_nsmul _
      nsmul_succ _ _ := by ext; exact succ_nsmul _ _
      zsmul_zero' _ := by ext; exact zero_zsmul _
      zsmul_succ' _ _ := by ext; exact SubNegMonoid.zsmul_succ' _ _
      zsmul_neg' _ _ := by ext; exact SubNegMonoid.zsmul_neg' _ _ }
  add_comp _ _ _ _ _ _ := by ext; apply Preadditive.add_comp
  comp_add _ _ _ _ _ _ := by ext; apply Preadditive.comp_add

section
variable (Z : ObjectProperty C)
example : inherited Z = Preadditive.fullSubcategory Z := rfl
example : sameZero Z = Preadditive.fullSubcategory Z := rfl
example : direct Z = Preadditive.fullSubcategory Z := rfl
end
end Alt

/- The final comparison alone, for the kernel trace. -/
run_meta do
  let env ← Lean.getEnv
  let some (Lean.ConstantInfo.defnInfo d) := env.find? `HistoricalR2.realInlineCone | throwError "no decl"
  let .ok ty := Lean.Kernel.check env {} d.value | throwError "check"
  let r := match Lean.Kernel.isDefEq env {} ty d.type with | .ok b => toString b | .error _ => "error"
  IO.println s!"final comparison: {r}"
