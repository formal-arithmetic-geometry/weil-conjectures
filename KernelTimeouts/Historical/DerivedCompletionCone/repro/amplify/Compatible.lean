import Four

namespace Compatible

open Minimal

def compose {X Y Z : SH} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨fun x ↦ g.toFun (f.toFun x), by rw [f.map_zero, g.map_zero],
    by intro x y; rw [f.map_add, g.map_add]⟩

structure Pair {X₀ X₁ Y₀ Y₁ : SH} (u : Hom X₀ X₁) (v : Hom Y₀ Y₁) where
  f₀ : Hom X₀ Y₀
  f₁ : Hom X₁ Y₁
  square : compose f₀ v = compose u f₁

theorem Pair.ext {X₀ X₁ Y₀ Y₁ : SH} {u : Hom X₀ X₁} {v : Hom Y₀ Y₁}
    {f g : Pair u v} (h₀ : f.f₀ = g.f₀) (h₁ : f.f₁ = g.f₁) : f = g := by
  cases f with
  | mk f₀ f₁ hf =>
    cases g with
    | mk g₀ g₁ hg =>
      cases h₀
      cases h₁
      rfl

def group {X₀ X₁ Y₀ Y₁ : SH} (u : Hom X₀ X₁) (v : Hom Y₀ Y₁) : G (Pair u v) where
  zero := {
    f₀ := (pointwise X₀ Y₀).zero
    f₁ := (pointwise X₁ Y₁).zero
    square := by
      apply Hom.ext
      funext x
      exact v.map_zero
  }
  add f g := {
    f₀ := (pointwise X₀ Y₀).add f.f₀ g.f₀
    f₁ := (pointwise X₁ Y₁).add f.f₁ g.f₁
    square := by
      apply Hom.ext
      funext x
      change v.toFun (Y₀.add (f.f₀.toFun x) (g.f₀.toFun x)) =
        Y₁.add (f.f₁.toFun (u.toFun x)) (g.f₁.toFun (u.toFun x))
      rw [v.map_add]
      have hf := congrArg (fun h : Hom X₀ Y₁ ↦ h.toFun x) f.square
      have hg := congrArg (fun h : Hom X₀ Y₁ ↦ h.toFun x) g.square
      change v.toFun (f.f₀.toFun x) = f.f₁.toFun (u.toFun x) at hf
      change v.toFun (g.f₀.toFun x) = g.f₁.toFun (u.toFun x) at hg
      rw [hf, hg]
  }
  zero_add := by
    intro f
    apply Pair.ext
    · exact (pointwise X₀ Y₀).zero_add f.f₀
    · exact (pointwise X₁ Y₁).zero_add f.f₁
  add_assoc := by
    intro f g h
    apply Pair.ext
    · exact (pointwise X₀ Y₀).add_assoc f.f₀ g.f₀ h.f₀
    · exact (pointwise X₁ Y₁).add_assoc f.f₁ g.f₁ h.f₁
  add_comm := by
    intro f g
    apply Pair.ext
    · exact (pointwise X₀ Y₀).add_comm f.f₀ g.f₀
    · exact (pointwise X₁ Y₁).add_comm f.f₁ g.f₁
  interchange := by
    intro a b c d
    apply Pair.ext
    · exact (pointwise X₀ Y₀).interchange a.f₀ b.f₀ c.f₀ d.f₀
    · exact (pointwise X₁ Y₁).interchange a.f₁ b.f₁ c.f₁ d.f₁

#print axioms Compatible.group

end Compatible
