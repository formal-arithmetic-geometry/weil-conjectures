import Mathlib.CategoryTheory.Preadditive.Basic
open CategoryTheory
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] (Z : ObjectProperty C)

-- 1. The two Hom types are not equal by definition.
example (X Y : Z.FullSubcategory) : True := by
  fail_if_success have : (X ⟶ Y) = (X.obj ⟶ Y.obj) := rfl
  trivial
-- 2. So the group of `C` cannot be used directly.
example (X Y : Z.FullSubcategory) : True := by
  fail_if_success have : AddCommGroup (X ⟶ Y) := Preadditive.homGroup X.obj Y.obj
  trivial
-- 3. Every operation written with `homMk`. This is accepted, and equal to Mathlib's group.
@[implicit_reducible] def written (X Y : Z.FullSubcategory) : AddCommGroup (X ⟶ Y) where
  zero := Z.homMk 0
  add f g := Z.homMk (f.hom + g.hom)
  neg f := Z.homMk (-f.hom)
  sub f g := Z.homMk (f.hom - g.hom)
  nsmul n f := Z.homMk (n • f.hom)
  zsmul n f := Z.homMk (n • f.hom)
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' _ _ := by ext; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext; exact SubNegMonoid.zsmul_neg' _ _
  add_comm _ _ := by ext; exact add_comm _ _
example (X Y : Z.FullSubcategory) : written Z X Y = Preadditive.homGroup X Y := rfl
-- 4. If Hom is literally the Hom of `C`, as in Mathlib before PR 26446, the group of `C` is accepted.
structure OldSub (Z : ObjectProperty C) where
  obj : C
  property : Z obj
instance : Category (OldSub Z) where
  Hom X Y := X.obj ⟶ Y.obj
  id X := 𝟙 X.obj
  comp f g := CategoryStruct.comp (obj := C) f g
instance : Preadditive (OldSub Z) where
  homGroup X Y := Preadditive.homGroup X.obj Y.obj
  add_comp _ _ _ _ _ _ := Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := Preadditive.comp_add _ _ _ _ _ _
