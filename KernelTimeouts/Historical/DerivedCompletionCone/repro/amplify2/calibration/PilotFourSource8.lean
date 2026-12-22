-- Generated calibration: Four, source, 8 blocks.
import NaturalFour

namespace ZeroDiagram

abbrev middlePair [ZM] (order : Bool) (K L : CH) : Outer :=
  ⟨fun _ ↦ (present order forwardFamily reverseFamily).middle (K, L)⟩

def middlePairDef [ZM] (order : Bool) (K L : CH) : Outer :=
  ⟨fun _ ↦ (present order forwardFamily reverseFamily).middle (K, L)⟩

def pilotSlow (order : Bool) (K L : Nat → CH) :
    (Section (middlePair order (K 0) (L 0)) × (Section (middlePair order (K 1) (L 0)) × (Section (middlePair order (K 2) (L 0)) × (Section (middlePair order (K 3) (L 0)) × (Section (middlePair order (K 4) (L 0)) × (Section (middlePair order (K 5) (L 0)) × (Section (middlePair order (K 6) (L 0)) × Section (middlePair order (K 7) (L 0))))))))) :=
  (zeroSection (middlePair order (K 0) (L 0)) , (zeroSection (middlePair order (K 1) (L 0)) , (zeroSection (middlePair order (K 2) (L 0)) , (zeroSection (middlePair order (K 3) (L 0)) , (zeroSection (middlePair order (K 4) (L 0)) , (zeroSection (middlePair order (K 5) (L 0)) , (zeroSection (middlePair order (K 6) (L 0)) , zeroSection (middlePair order (K 7) (L 0)))))))))

def pilotFast (order : Bool) (K L : Nat → CH) :
    (Section (middlePairDef order (K 0) (L 0)) × (Section (middlePairDef order (K 1) (L 0)) × (Section (middlePairDef order (K 2) (L 0)) × (Section (middlePairDef order (K 3) (L 0)) × (Section (middlePairDef order (K 4) (L 0)) × (Section (middlePairDef order (K 5) (L 0)) × (Section (middlePairDef order (K 6) (L 0)) × Section (middlePairDef order (K 7) (L 0))))))))) :=
  (zeroSection (middlePairDef order (K 0) (L 0)) , (zeroSection (middlePairDef order (K 1) (L 0)) , (zeroSection (middlePairDef order (K 2) (L 0)) , (zeroSection (middlePairDef order (K 3) (L 0)) , (zeroSection (middlePairDef order (K 4) (L 0)) , (zeroSection (middlePairDef order (K 5) (L 0)) , (zeroSection (middlePairDef order (K 6) (L 0)) , zeroSection (middlePairDef order (K 7) (L 0)))))))))

#print axioms ZeroDiagram.pilotSlow
#print axioms ZeroDiagram.pilotFast

end ZeroDiagram
