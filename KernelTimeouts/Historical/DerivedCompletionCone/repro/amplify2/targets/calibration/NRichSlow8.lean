import TargetsRich
namespace ZeroDiagram
def exampleSlow (swap : Bool) (Y : Nat → SH) : Sections swap Y 8 := zeroSections swap Y 8
#print axioms exampleSlow
end ZeroDiagram
