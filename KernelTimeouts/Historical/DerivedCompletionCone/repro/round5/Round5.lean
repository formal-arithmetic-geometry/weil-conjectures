import Init

set_option maxHeartbeats 0

namespace Repro5

universe u

structure Tag {α : Sort u} (x : α) : Type where
  token : Unit

def pack {α : Sort u} (x : α) : Tag x := ⟨()⟩

class Good (C : Type) : Prop where
  ok : True

def Base (R : Type) : Type := R
def Envelope (R : Type) : Type := R

instance instGoodBase (R : Type) : Good (Base R) := ⟨trivial⟩

structure SH where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  zero_add : ∀ x, add zero x = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)

structure Hom (X Y : SH) where
  toFun : X.Carrier → Y.Carrier

def comp {X M Y : SH} (f : Hom X M) (g : Hom M Y) : Hom X Y :=
  ⟨fun x ↦ g.toFun (f.toFun x)⟩

structure G (A : Type) where
  zero : A
  add : A → A → A
  zero_add : ∀ x, add zero x = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)

class PA where
  homGroup : (X Y : SH) → G (Hom X Y)

def pointwise (X Y : SH) : G (Hom X Y) where
  zero := ⟨fun _ ↦ Y.zero⟩
  add f g := ⟨fun x ↦ Y.add (f.toFun x) (g.toFun x)⟩
  zero_add := by
    intro f
    cases f with
    | mk f =>
      congr 1
      funext x
      exact Y.zero_add (f x)
  add_assoc := by
    intro f g h
    cases f with
    | mk f =>
      cases g with
      | mk g =>
        cases h with
        | mk h =>
          congr 1
          funext x
          exact Y.add_assoc (f x) (g x) (h x)

instance instPABuild [Good (Base (Envelope Nat))] : PA where
  homGroup := pointwise

def paEval : PA where
  homGroup X Y := {
    zero := ⟨fun _ ↦ Y.zero⟩
    add f g := ⟨fun x ↦ Y.add (f.toFun x) (g.toFun x)⟩
    zero_add := by
      intro f
      cases f with
      | mk f =>
        congr 1
        funext x
        exact Y.zero_add (f x)
    add_assoc := by
      intro f g h
      cases f with
      | mk f =>
        cases g with
        | mk g =>
          cases h with
          | mk h =>
            congr 1
            funext x
            exact Y.add_assoc (f x) (g x) (h x)
  }

class ZM where
  zero : (X Y : SH) → Hom X Y

instance instZM [p : PA] : ZM where
  zero X Y := (p.homGroup X Y).zero

structure CH [ZM] where
  X : Nat → SH
  d : (i : Nat) → Hom (X i) (X (i+1))
  d_comp : ∀ i, comp (d i) (d (i+1)) = ZM.zero (X i) (X (i+2))

def naturalGroup (K L : CH) : Tag (paEval.homGroup (K.X 0) (L.X 1)) :=
  pack (paEval.homGroup (K.X 0) (L.X 1))

def naturalZero (K L : CH) : Tag ((paEval.homGroup (K.X 0) (L.X 1)).zero) :=
  pack ((paEval.homGroup (K.X 0) (L.X 1)).zero)

def naturalLaw (K : CH) :
    Tag (comp (K.d 0) (K.d 1) = ZM.zero (K.X 0) (K.X 2)) :=
  pack (comp (K.d 0) (K.d 1) = ZM.zero (K.X 0) (K.X 2))

def naturalLawEval (K : CH) :
    Tag (comp (K.d 0) (K.d 1) = (paEval.homGroup (K.X 0) (K.X 2)).zero) :=
  pack (comp (K.d 0) (K.d 1) = (paEval.homGroup (K.X 0) (K.X 2)).zero)

structure Frag (X Y : SH) where
  f : Hom X Y
  law : f = (paEval.homGroup X Y).zero

def naturalFrag (K L : CH) :
    Tag (show Frag (K.X 0) (L.X 1) from
      ⟨(paEval.homGroup (K.X 0) (L.X 1)).zero, rfl⟩) :=
  pack (show Frag (K.X 0) (L.X 1) from
    ⟨(paEval.homGroup (K.X 0) (L.X 1)).zero, rfl⟩)

structure InnerF [ZM] where
  map : (K L : CH) → Frag (K.X 0) (L.X 1)

abbrev innerF [ZM] : InnerF := {
  map := fun K L ↦ ⟨(paEval.homGroup (K.X 0) (L.X 1)).zero, rfl⟩
}

def naturalMap (K L : CH) : Tag (innerF.map K L) :=
  pack (innerF.map K L)

structure UF [ZM] where
  obj : CH × CH → SH
  map : (p q : CH × CH) → Frag (p.1.X 0) (q.2.X 1)

abbrev U [ZM] : UF := {
  obj := fun p ↦ p.1.X 0
  map := fun p q ↦ innerF.map p.1 q.2
}

abbrev Ucheap [ZM] : UF := {
  obj := fun p ↦ p.1.X 0
  map := fun _ q ↦ ⟨⟨fun _ ↦ (q.2.X 1).zero⟩, rfl⟩
}

theorem U_eq_Ucheap [ZM] : (U : UF) = Ucheap := rfl

def transform [ZM] (v : UF) : UF := {
  obj := v.obj
  map := v.map
}

def selectObj [ZM] (v : UF) (p : CH × CH) : SH := v.obj p

def transformSelect [ZM] (v : UF) : UF := {
  obj := fun p ↦ selectObj v p
  map := v.map
}

class MC [ZM] where
  tensorObj : CH → CH → SH
  whiskerLeft : (K X Y : CH) → Frag (K.X 0) (Y.X 1)

instance instMC [ZM] : MC where
  tensorObj := fun K Y ↦ (transform U).obj (K, Y)
  whiskerLeft := fun K X Y ↦ (transform U).map (K, X) (K, Y)

def mcSelect [ZM] : MC where
  tensorObj := fun K Y ↦ (transformSelect U).obj (K, Y)
  whiskerLeft := fun K X Y ↦ (transformSelect U).map (K, X) (K, Y)

def mcDirect [ZM] : MC where
  tensorObj := fun K Y ↦ U.obj (K, Y)
  whiskerLeft := fun K X Y ↦ U.map (K, X) (K, Y)

def mcCheap [ZM] : MC where
  tensorObj := fun K Y ↦ (transformSelect Ucheap).obj (K, Y)
  whiskerLeft := fun K X Y ↦ Ucheap.map (K, X) (K, Y)

structure OuterF [ZM] (K : CH) where
  obj : CH → SH
  map : (X Y : CH) → Frag (K.X 0) (Y.X 1)

structure Family [ZM] where
  atObj : (K : CH) → OuterF K

def family [ZM] (m : MC) : Family where
  atObj K := {
    obj := fun Y ↦ m.tensorObj K Y
    map := fun X Y ↦ m.whiskerLeft K X Y
  }

abbrev leftAP [ZM] [m : MC] (K : CH) : OuterF K := (family m).atObj K
def leftDP [ZM] [m : MC] (K : CH) : OuterF K := (family m).atObj K

abbrev leftAI [ZM] [m : MC] (K : CH) : OuterF K := {
  obj := fun Y ↦ m.tensorObj K Y
  map := fun X Y ↦ m.whiskerLeft K X Y
}

def leftDI [ZM] [m : MC] (K : CH) : OuterF K := {
  obj := fun Y ↦ m.tensorObj K Y
  map := fun X Y ↦ m.whiskerLeft K X Y
}

def demoAP (K : CH) : Tag (leftAP K) := pack (leftAP K)
def demoDP (K : CH) : Tag (leftDP K) := pack (leftDP K)
def demoAI (K : CH) : Tag (leftAI K) := pack (leftAI K)
def demoDI (K : CH) : Tag (leftDI K) := pack (leftDI K)

def demoAligned [z : ZM] [m : MC] (K : CH) : Tag (leftAP K) :=
  pack (leftAP K)

def demoAPS (K : CH) : Tag (leftAP (m := mcSelect) K) :=
  pack (leftAP (m := mcSelect) K)

def demoDPS (K : CH) : Tag (leftDP (m := mcSelect) K) :=
  pack (leftDP (m := mcSelect) K)

def demoAPDirect (K : CH) : Tag (leftAP (m := mcDirect) K) :=
  pack (leftAP (m := mcDirect) K)

structure OuterObj [ZM] (K : CH) where
  obj : CH → SH

abbrev leftAPObj [ZM] [m : MC] (K : CH) : OuterObj K :=
  ⟨fun Y ↦ m.tensorObj K Y⟩

def leftDPObj [ZM] [m : MC] (K : CH) : OuterObj K :=
  ⟨fun Y ↦ m.tensorObj K Y⟩

def demoAPObj (K : CH) : Tag (leftAPObj (m := mcSelect) K) :=
  pack (leftAPObj (m := mcSelect) K)

def demoDPObj (K : CH) : Tag (leftDPObj (m := mcSelect) K) :=
  pack (leftDPObj (m := mcSelect) K)

def demoAPCheap (K : CH) : Tag (leftAPObj (m := mcCheap) K) :=
  pack (leftAPObj (m := mcCheap) K)

#print axioms Repro5.naturalGroup
#print axioms Repro5.naturalZero
#print axioms Repro5.naturalLaw
#print axioms Repro5.naturalLawEval
#print axioms Repro5.naturalFrag
#print axioms Repro5.naturalMap
#print axioms Repro5.demoAP
#print axioms Repro5.demoDP
#print axioms Repro5.demoAI
#print axioms Repro5.demoDI
#print axioms Repro5.demoAligned
#print axioms Repro5.demoAPS
#print axioms Repro5.demoDPS
#print axioms Repro5.demoAPDirect
#print axioms Repro5.demoAPObj
#print axioms Repro5.demoDPObj
#print axioms Repro5.demoAPCheap
#print axioms Repro5.U_eq_Ucheap

end Repro5
