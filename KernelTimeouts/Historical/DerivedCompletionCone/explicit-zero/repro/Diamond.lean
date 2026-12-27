import WeilConjectures.CategoryTheory.DerivedCategory.Complete.Defs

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


open Lean in
run_cmd do
  for (n, _) in (← getEnv).constants.map₁.toList do
    if (`CategoryTheory.ObjectProperty).isPrefixOf n && (n.toString.splitOn "HasZeroMorphismsFullSub").length > 1 then logInfo m!"{n}"

-- Preadditive.fullSubcategory | with_reducible rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) :
    @Preadditive.preadditiveHasZeroMorphisms _ _ (Preadditive.fullSubcategory Z) = ObjectProperty.instHasZeroMorphismsFullSubcategory Z := by with_reducible rfl
-- zero Preadditive.fullSubcategory | with_reducible rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) (P Q : Z.FullSubcategory) :
    letI := Preadditive.fullSubcategory Z; (0 : P ⟶ Q) = Z.homMk 0 := by with_reducible rfl

-- Preadditive.fullSubcategory | with_reducible_and_instances rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) :
    @Preadditive.preadditiveHasZeroMorphisms _ _ (Preadditive.fullSubcategory Z) = ObjectProperty.instHasZeroMorphismsFullSubcategory Z := by with_reducible_and_instances rfl
-- zero Preadditive.fullSubcategory | with_reducible_and_instances rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) (P Q : Z.FullSubcategory) :
    letI := Preadditive.fullSubcategory Z; (0 : P ⟶ Q) = Z.homMk 0 := by with_reducible_and_instances rfl

-- Preadditive.fullSubcategory | rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) :
    @Preadditive.preadditiveHasZeroMorphisms _ _ (Preadditive.fullSubcategory Z) = ObjectProperty.instHasZeroMorphismsFullSubcategory Z := by rfl
-- zero Preadditive.fullSubcategory | rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) (P Q : Z.FullSubcategory) :
    letI := Preadditive.fullSubcategory Z; (0 : P ⟶ Q) = Z.homMk 0 := by rfl

-- Alt.inherited | with_reducible rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) :
    @Preadditive.preadditiveHasZeroMorphisms _ _ (Alt.inherited Z) = ObjectProperty.instHasZeroMorphismsFullSubcategory Z := by with_reducible rfl
-- zero Alt.inherited | with_reducible rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) (P Q : Z.FullSubcategory) :
    letI := Alt.inherited Z; (0 : P ⟶ Q) = Z.homMk 0 := by with_reducible rfl

-- Alt.inherited | with_reducible_and_instances rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) :
    @Preadditive.preadditiveHasZeroMorphisms _ _ (Alt.inherited Z) = ObjectProperty.instHasZeroMorphismsFullSubcategory Z := by with_reducible_and_instances rfl
-- zero Alt.inherited | with_reducible_and_instances rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) (P Q : Z.FullSubcategory) :
    letI := Alt.inherited Z; (0 : P ⟶ Q) = Z.homMk 0 := by with_reducible_and_instances rfl

-- Alt.inherited | rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) :
    @Preadditive.preadditiveHasZeroMorphisms _ _ (Alt.inherited Z) = ObjectProperty.instHasZeroMorphismsFullSubcategory Z := by rfl
-- zero Alt.inherited | rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) (P Q : Z.FullSubcategory) :
    letI := Alt.inherited Z; (0 : P ⟶ Q) = Z.homMk 0 := by rfl

-- Alt.sameZero | with_reducible rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) :
    @Preadditive.preadditiveHasZeroMorphisms _ _ (Alt.sameZero Z) = ObjectProperty.instHasZeroMorphismsFullSubcategory Z := by with_reducible rfl
-- zero Alt.sameZero | with_reducible rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) (P Q : Z.FullSubcategory) :
    letI := Alt.sameZero Z; (0 : P ⟶ Q) = Z.homMk 0 := by with_reducible rfl

-- Alt.sameZero | with_reducible_and_instances rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) :
    @Preadditive.preadditiveHasZeroMorphisms _ _ (Alt.sameZero Z) = ObjectProperty.instHasZeroMorphismsFullSubcategory Z := by with_reducible_and_instances rfl
-- zero Alt.sameZero | with_reducible_and_instances rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) (P Q : Z.FullSubcategory) :
    letI := Alt.sameZero Z; (0 : P ⟶ Q) = Z.homMk 0 := by with_reducible_and_instances rfl

-- Alt.sameZero | rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) :
    @Preadditive.preadditiveHasZeroMorphisms _ _ (Alt.sameZero Z) = ObjectProperty.instHasZeroMorphismsFullSubcategory Z := by rfl
-- zero Alt.sameZero | rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) (P Q : Z.FullSubcategory) :
    letI := Alt.sameZero Z; (0 : P ⟶ Q) = Z.homMk 0 := by rfl

-- Alt.direct | with_reducible rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) :
    @Preadditive.preadditiveHasZeroMorphisms _ _ (Alt.direct Z) = ObjectProperty.instHasZeroMorphismsFullSubcategory Z := by with_reducible rfl
-- zero Alt.direct | with_reducible rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) (P Q : Z.FullSubcategory) :
    letI := Alt.direct Z; (0 : P ⟶ Q) = Z.homMk 0 := by with_reducible rfl

-- Alt.direct | with_reducible_and_instances rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) :
    @Preadditive.preadditiveHasZeroMorphisms _ _ (Alt.direct Z) = ObjectProperty.instHasZeroMorphismsFullSubcategory Z := by with_reducible_and_instances rfl
-- zero Alt.direct | with_reducible_and_instances rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) (P Q : Z.FullSubcategory) :
    letI := Alt.direct Z; (0 : P ⟶ Q) = Z.homMk 0 := by with_reducible_and_instances rfl

-- Alt.direct | rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) :
    @Preadditive.preadditiveHasZeroMorphisms _ _ (Alt.direct Z) = ObjectProperty.instHasZeroMorphismsFullSubcategory Z := by rfl
-- zero Alt.direct | rfl
open CategoryTheory in
example {C : Type*} [Category* C] [Preadditive C] (Z : ObjectProperty C) (P Q : Z.FullSubcategory) :
    letI := Alt.direct Z; (0 : P ⟶ Q) = Z.homMk 0 := by rfl
