import Four

namespace TransportFour

open Minimal

structure Wrap (A : Type) where
  val : A

abbrev transport {A : Type} (g : G A) : G (Wrap A) := {
  zero := ⟨g.zero⟩
  add := fun x y ↦ ⟨g.add x.val y.val⟩
  zero_add := fun x ↦ congrArg Wrap.mk (g.zero_add x.val)
  add_assoc := fun x y z ↦ congrArg Wrap.mk (g.add_assoc x.val y.val z.val)
  add_comm := fun x y ↦ congrArg Wrap.mk (g.add_comm x.val y.val)
  interchange := fun a b c d ↦
    congrArg Wrap.mk (g.interchange a.val b.val c.val d.val)
}

#print axioms TransportFour.transport

end TransportFour
