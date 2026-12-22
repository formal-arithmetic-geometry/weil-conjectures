import sys
def build(base):
    s=open(f"../Natural{base}.lean").read(); rich="neg" in s
    P="by intro _ _; rfl, by intro _; rfl" if rich else "by intro _ _; rfl"
    a=s[:s.index("-- Such a structure together with stability")]
    raw=s[s.index("-- The pointwise construction, kept"):s.index("-- Build the stable pointwise")]
    prod=s[s.index("-- The coordinatewise product"):s.index("-- A two-step diagram with zero composite.")]
    new=f'''-- An additive structure on all maps into Y, whose zero maps are stable under precomposition.
class PA (Y : SH) where
  homGroup : (X : SH) → G (Hom X Y)
  stable : ∀ (W X : SH) (f : Hom W X), compose f (homGroup X).zero = (homGroup W).zero

'''
    inst=f'''-- The pointwise structure on maps into Y, with the proved stability.
instance instPABuild {{Y : SH}} [StableZero (zerosOf paEval)] : PA Y where
  homGroup X := paEval.homGroup X Y
  stable W X := StableZero.precompose (z := zerosOf paEval) W X Y

-- The zero maps into Y, as used by diagrams.
class ZM (Y : SH) where
  zero : (X : SH) → Hom X Y
  precompose : ∀ (W X : SH) (f : Hom W X), compose f (zero X) = zero W

instance instZM {{Y : SH}} [p : PA Y] : ZM Y where
  zero X := (p.homGroup X).zero
  precompose := p.stable

-- A complex A → B → Y.
structure Complex (Y : SH) [ZM Y] where
  A : SH
  B : SH
  d : Hom A B
  e : Hom B Y
  zero_composite : compose d e = ZM.zero A

'''
    tail=f'''-- A diagram X → M → Y with zero composite.
structure TwoStep (X M Y : SH) [ZM Y] where
  first : Hom X M
  second : Hom M Y
  zero_composite : compose first second = ZM.zero X

-- A choice of such a diagram A → M → Y for every complex A → B → Y.
structure DiagramFamily (Y : SH) [ZM Y] where
  middle : Complex Y → SH
  diagram : (K : Complex Y) → TwoStep K.A (middle K) Y

-- The inclusion a ↦ (a, 0) into A × Y, followed by the projection to Y.
abbrev forwardFamily (Y : SH) [ZM Y] : DiagramFamily Y where
  middle K := product K.A Y
  diagram K := {{
    first := pair (identity K.A) (ZM.zero K.A)
    second := ⟨fun q ↦ q.2, rfl, {P}⟩
    zero_composite := rfl }}

-- The same diagram with the coordinates in the other order.
abbrev reverseFamily (Y : SH) [ZM Y] : DiagramFamily Y where
  middle K := product Y K.A
  diagram K := {{
    first := pair (ZM.zero K.A) (identity K.A)
    second := ⟨fun q ↦ q.1, rfl, {P}⟩
    zero_composite := rfl }}

def present {{Y : SH}} [ZM Y] (swap : Bool) (forward reverse : DiagramFamily Y) : DiagramFamily Y :=
  if swap then reverse else forward

-- An object for every complex over Y, and a choice of element in each of them.
structure Objects (Y : SH) [ZM Y] where
  obj : Complex Y → SH

structure Section {{Y : SH}} [ZM Y] (T : Objects Y) where
  value : ∀ K : Complex Y, (T.obj K).Carrier

def zeroSection {{Y : SH}} [ZM Y] (T : Objects Y) : Section T :=
  ⟨fun K ↦ (T.obj K).zero⟩

-- The middle objects of the chosen diagrams.  The one-keyword control is `middleObjectsDef`.
abbrev middleObjects (swap : Bool) (Y : SH) [ZM Y] : Objects Y :=
  ⟨(present swap (forwardFamily Y) (reverseFamily Y)).middle⟩

def middleObjectsDef (swap : Bool) (Y : SH) [ZM Y] : Objects Y :=
  ⟨(present swap (forwardFamily Y) (reverseFamily Y)).middle⟩

-- Sections over the first n targets Y 0, ..., Y (n-1).
abbrev Sections (swap : Bool) (Y : Nat → SH) [∀ i, ZM (Y i)] : Nat → Type 1
  | 0 => PUnit
  | n + 1 => Sections swap Y n × Section (middleObjects swap (Y n))

abbrev SectionsDef (swap : Bool) (Y : Nat → SH) [∀ i, ZM (Y i)] : Nat → Type 1
  | 0 => PUnit
  | n + 1 => SectionsDef swap Y n × Section (middleObjectsDef swap (Y n))

def zeroSections (swap : Bool) (Y : Nat → SH) [∀ i, ZM (Y i)] : (n : Nat) → Sections swap Y n
  | 0 => ⟨⟩
  | n + 1 => (zeroSections swap Y n, zeroSection _)

def zeroSectionsDef (swap : Bool) (Y : Nat → SH) [∀ i, ZM (Y i)] : (n : Nat) → SectionsDef swap Y n
  | 0 => ⟨⟩
  | n + 1 => (zeroSectionsDef swap Y n, zeroSection _)

end ZeroDiagram
'''
    open(f"Targets{base}.lean","w").write(a+raw+new+inst+prod+tail)
    pt=open("harness/template.lean.txt").read()
    for n in map(int,sys.argv[1:]):
        for v,x in (("Slow",""),("Fast","Def")):
            m=f"N{base}{v}{n}"
            open("calibration/"+m+".lean","w").write(f"import Targets{base}\nnamespace ZeroDiagram\ndef example{v} (swap : Bool) (Y : Nat → SH) : Sections{x} swap Y {n} := zeroSections{x} swap Y {n}\n#print axioms example{v}\nend ZeroDiagram\n")
            open("harness/Probe"+m+".lean","w").write(pt.replace("PilotRichBoth2",m).replace("#[``ZeroDiagram.pilotSlow, ``ZeroDiagram.pilotFast]",f"#[``ZeroDiagram.example{v}]"))
for b in ("Rich","Four"): build(b)
