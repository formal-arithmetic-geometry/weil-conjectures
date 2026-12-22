import TargetsRich
namespace ZeroDiagram
def exampleSlow (swap : Bool) (Y : Nat → SH) : Sections swap Y 16 := zeroSections swap Y 16
#print axioms exampleSlow
end ZeroDiagram
