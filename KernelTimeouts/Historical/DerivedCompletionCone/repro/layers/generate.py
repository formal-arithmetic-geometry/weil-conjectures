"""Sources for LAYERS.md: GRID % (m,n,m,n), layered(k,L), ops(k,L), ops(k,L,same=True), deflayer(k,L).
The control changes `abbrev middleObjects` (grid) or `abbrev diagrams` (layers) to `def`.
Usage: generate.py grid 4 4 | product 2 5 | ops 2 8"""
import sys
g=open("../simplified/TargetsForwardAbbrev.lean").read()
g="import Init\n\n"+g[g.index("namespace ZeroDiagram"):]
common=g[:g.index("-- An object for every complex over Y")]
GRID=g[:g.index("-- The product of the section spaces for the targets")]+'''-- The product F 0 × ... × F (n-1), and its elements given by components.
abbrev FiniteProduct (F : Nat → Type 1) : Nat → Type 1
  | 0 => PUnit
  | n + 1 => FiniteProduct F n × F n

def FiniteProduct.ofComponents {F : Nat → Type 1} (f : (i : Nat) → F i) : (n : Nat) → FiniteProduct F n
  | 0 => ⟨⟩
  | n + 1 => (ofComponents f n, f n)

-- Sections of the middle objects for all targets X i × Y j with i < m and j < n.
abbrev GridSections (X Y : Nat → SH) [∀ i j, ZM (product (X i) (Y j))] (m n : Nat) : Type 1 :=
  FiniteProduct (fun i ↦ FiniteProduct (fun j ↦ Section (middleObjects (product (X i) (Y j)))) n) m

def zeroGrid (X Y : Nat → SH) [∀ i j, ZM (product (X i) (Y j))] (m n : Nat) : GridSections X Y m n :=
  FiniteProduct.ofComponents (fun _ ↦ FiniteProduct.ofComponents (fun _ ↦ zeroSection _) n) m

end ZeroDiagram

open ZeroDiagram

def canonicalSections (X Y : Nat → SH) : GridSections X Y %d %d := zeroGrid X Y %d %d

#print axioms canonicalSections
'''
def layered(k,L):
    F=[("left","product A Y"),("right","product Y A"),("double","product Y Y"),("outer","product A A")][:k]
    fields="\n".join(f"  {n} : P ({t})" for n,t in F); vals=", ".join("f _" for _ in F)
    S=" × ".join(f"S _ D.{n}" for n,_ in F); z=", ".join(f"zero _ D.{n}" for n,_ in F)
    fam="(fun Y ↦ forwardFamily Y)"; sec="DiagramFamily.Sections"; ze="DiagramFamily.zero"
    for i in range(L):
        fam=f"layer A ({fam})" if i else f"layer A {fam}"; sec=f"Layer.Sections ({sec})" if i else f"Layer.Sections {sec}"; ze=f"Layer.zero ({ze})" if i else f"Layer.zero {ze}"
    c=common
    # generic base family uses the family of instances
    return c+f'''-- One choice of an element in the middle object of every diagram of a family.
def DiagramFamily.Sections [∀ Y, ZM Y] (Y : SH) (D : DiagramFamily Y) : Type 1 :=
  ∀ K : Complex Y, (D.middle K).Carrier

def DiagramFamily.zero [∀ Y, ZM Y] (Y : SH) (D : DiagramFamily Y) : DiagramFamily.Sections Y D :=
  fun K ↦ (D.middle K).zero

-- One layer: the same kind of data P for {k} targets built from Y and A.
structure Layer (A : SH) (P : SH → Type 1) (Y : SH) : Type 1 where
{fields}

abbrev layer (A : SH) {{P : SH → Type 1}} (f : (Y : SH) → P Y) (Y : SH) : Layer A P Y :=
  ⟨{vals}⟩

-- Sections of a layer are given fieldwise.
def Layer.Sections {{A : SH}} {{P : SH → Type 1}} (S : (Y : SH) → P Y → Type 1) (Y : SH) (D : Layer A P Y) : Type 1 :=
  {S}

def Layer.zero {{A : SH}} {{P : SH → Type 1}} {{S : (Y : SH) → P Y → Type 1}} (zero : (Y : SH) → (D : P Y) → S Y D)
    (Y : SH) (D : Layer A P Y) : Layer.Sections S Y D :=
  ({z})

-- {L} layers of {k} fields on top of the standard diagrams.  The control changes only the next keyword.
abbrev diagrams [∀ Y, ZM Y] (A Y : SH) :=
  {fam} Y

end ZeroDiagram

open ZeroDiagram

def canonicalSections (A Y : SH) : {sec} Y (diagrams A Y) :=
  {ze} Y (diagrams A Y)

#print axioms canonicalSections
'''
def ops(k,L,same=False):
    s=layered(k,L); N=["F","G","H"][:k]
    for a,b in zip(["product A Y","product Y A","product Y Y"],N): s=s.replace(f"P ({a})",f"P ({'F' if same else b} Y)")
    s=s.replace("built from Y and A","obtained from Y")
    sig=f"({' '.join(N)} : SH → SH)"; use=" ".join(N)
    i=s.index("-- One layer"); a,b=s[:i],s[i:]
    b=b.replace("(A : SH)",sig).replace("{A : SH}","{"+sig[1:-1]+"}").replace("Layer A P","Layer "+use+" P").replace("layer A","layer "+use).replace("(A Y : SH)",sig+" (Y : SH)").replace("diagrams A Y","diagrams "+use+" Y")
    return a+b
def deflayer(k,L): return ops(k,L).replace("abbrev layer ","def layer ")
if __name__=="__main__":
    kind,x,y=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
    print({"grid":lambda:GRID%(x,y,x,y),"product":lambda:layered(x,y),"ops":lambda:ops(x,y)}[kind](),end="")
