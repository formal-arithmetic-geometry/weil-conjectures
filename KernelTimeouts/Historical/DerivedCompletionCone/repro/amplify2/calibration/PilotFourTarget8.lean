-- Generated calibration: Four, target, 8 blocks.
import NaturalFour

namespace ZeroDiagram

abbrev middlePair [ZM] (order : Bool) (K L : CH) : Outer :=
  ⟨fun _ ↦ (present order forwardFamily reverseFamily).middle (K, L)⟩

def middlePairDef [ZM] (order : Bool) (K L : CH) : Outer :=
  ⟨fun _ ↦ (present order forwardFamily reverseFamily).middle (K, L)⟩

def pilotSlow (order : Bool) (K L : Nat → CH) :
    (Section (middlePair order (K 0) (L 0)) × (Section (middlePair order (K 0) (L 1)) × (Section (middlePair order (K 0) (L 2)) × (Section (middlePair order (K 0) (L 3)) × (Section (middlePair order (K 0) (L 4)) × (Section (middlePair order (K 0) (L 5)) × (Section (middlePair order (K 0) (L 6)) × Section (middlePair order (K 0) (L 7))))))))) :=
  (zeroSection (middlePair order (K 0) (L 0)) , (zeroSection (middlePair order (K 0) (L 1)) , (zeroSection (middlePair order (K 0) (L 2)) , (zeroSection (middlePair order (K 0) (L 3)) , (zeroSection (middlePair order (K 0) (L 4)) , (zeroSection (middlePair order (K 0) (L 5)) , (zeroSection (middlePair order (K 0) (L 6)) , zeroSection (middlePair order (K 0) (L 7)))))))))

def pilotFast (order : Bool) (K L : Nat → CH) :
    (Section (middlePairDef order (K 0) (L 0)) × (Section (middlePairDef order (K 0) (L 1)) × (Section (middlePairDef order (K 0) (L 2)) × (Section (middlePairDef order (K 0) (L 3)) × (Section (middlePairDef order (K 0) (L 4)) × (Section (middlePairDef order (K 0) (L 5)) × (Section (middlePairDef order (K 0) (L 6)) × Section (middlePairDef order (K 0) (L 7))))))))) :=
  (zeroSection (middlePairDef order (K 0) (L 0)) , (zeroSection (middlePairDef order (K 0) (L 1)) , (zeroSection (middlePairDef order (K 0) (L 2)) , (zeroSection (middlePairDef order (K 0) (L 3)) , (zeroSection (middlePairDef order (K 0) (L 4)) , (zeroSection (middlePairDef order (K 0) (L 5)) , (zeroSection (middlePairDef order (K 0) (L 6)) , zeroSection (middlePairDef order (K 0) (L 7)))))))))

#print axioms ZeroDiagram.pilotSlow
#print axioms ZeroDiagram.pilotFast

end ZeroDiagram
