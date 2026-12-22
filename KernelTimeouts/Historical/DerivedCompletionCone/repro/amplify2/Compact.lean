import NaturalRich

namespace ZeroDiagram

abbrev middlePair [ZM] (order : Bool) (K L : CH) : Outer :=
  ⟨fun _ ↦ (present order forwardFamily reverseFamily).middle (K, L)⟩

def middlePairDef [ZM] (order : Bool) (K L : CH) : Outer :=
  ⟨fun _ ↦ (present order forwardFamily reverseFamily).middle (K, L)⟩

-- A balanced product of canonical zero sections for distinct chain pairs.
def sectionTreeSlow (order : Bool) (K L : Nat → CH) : Nat → Nat → Type 1
  | 0, i => Section (middlePair order (K i) (L i))
  | d + 1, i => sectionTreeSlow order K L d i ×
      sectionTreeSlow order K L d (i + 2 ^ d)

def sectionTreeFast (order : Bool) (K L : Nat → CH) : Nat → Nat → Type 1
  | 0, i => Section (middlePairDef order (K i) (L i))
  | d + 1, i => sectionTreeFast order K L d i ×
      sectionTreeFast order K L d (i + 2 ^ d)

def zeroTreeSlow (order : Bool) (K L : Nat → CH) :
    (d i : Nat) → sectionTreeSlow order K L d i
  | 0, i => zeroSection (middlePair order (K i) (L i))
  | d + 1, i => (zeroTreeSlow order K L d i,
      zeroTreeSlow order K L d (i + 2 ^ d))

def zeroTreeFast (order : Bool) (K L : Nat → CH) :
    (d i : Nat) → sectionTreeFast order K L d i
  | 0, i => zeroSection (middlePairDef order (K i) (L i))
  | d + 1, i => (zeroTreeFast order K L d i,
      zeroTreeFast order K L d (i + 2 ^ d))

def compactSlow (order : Bool) (K L : Nat → CH) :
    sectionTreeSlow order K L 3 0 := zeroTreeSlow order K L 3 0

def compactFast (order : Bool) (K L : Nat → CH) :
    sectionTreeFast order K L 3 0 := zeroTreeFast order K L 3 0

-- Sixteen nominal pairs remain under two free index binders.
def indexedSlow (order : Bool) (K L : Nat → CH) :
    ∀ i j : Fin 4, Section (middlePair order (K i.val) (L j.val)) :=
  fun i j ↦ zeroSection (middlePair order (K i.val) (L j.val))

def indexedFast (order : Bool) (K L : Nat → CH) :
    ∀ i j : Fin 4, Section (middlePairDef order (K i.val) (L j.val)) :=
  fun i j ↦ zeroSection (middlePairDef order (K i.val) (L j.val))

#print axioms ZeroDiagram.compactSlow
#print axioms ZeroDiagram.compactFast
#print axioms ZeroDiagram.indexedSlow
#print axioms ZeroDiagram.indexedFast

end ZeroDiagram
