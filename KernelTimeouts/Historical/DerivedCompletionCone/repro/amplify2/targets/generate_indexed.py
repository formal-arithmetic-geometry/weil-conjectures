import re,sys
def conv(base):
    s=open(f"../Natural{base}.lean").read()
    s=s[:s.index("-- Choose the coordinate presentation")]
    s=s.replace("class PA where","class PA (i : Nat) where").replace("instance instPABuild [","instance instPABuild {i : Nat} [").replace("] : PA where","] : PA i where")
    s=s.replace("class ZM where","class ZM (i : Nat) where").replace("instance instZM [p : PA] : ZM where","instance instZM {i : Nat} [p : PA i] : ZM i where")
    s=s.replace("structure CH [ZM]","structure CH (i : Nat) [ZM i]").replace("structure DiagramFamily [ZM]","structure DiagramFamily (i : Nat) [ZM i]").replace("structure Outer [ZM]","structure Outer (i : Nat) [ZM i]").replace("structure TwoStep [ZM]","structure TwoStep (i : Nat) [ZM i]")
    s=s.replace("[ZM]","{i : Nat} [ZM i]")
    s=s.replace("ZM.zero","ZM.zero i")
    s=re.sub(r"\bCH × CH\b","CH i × CH i",s); s=s.replace("(K : CH)","(K : CH i)").replace("∀ Y : CH,","∀ Y : CH i,").replace("obj : CH → SH","obj : CH i → SH")
    s=s.replace(": DiagramFamily :=",": DiagramFamily i :=").replace("(forward reverse : DiagramFamily)","(forward reverse : DiagramFamily i)").replace("TwoStep (p.1.X 0)","TwoStep i (p.1.X 0)").replace("(T : Outer)","(T : Outer i)")
    s=s.replace("ZM.zero i (X 0) (X 2)","ZM.zero i (X 0) (X 2)")
    s+='''abbrev middlePair (i : Nat) [ZM i] (order : Bool) (K L : CH i) : Outer i :=
  ⟨fun _ ↦ (present (i := i) order forwardFamily reverseFamily).middle (K, L)⟩
def middlePairDef (i : Nat) [ZM i] (order : Bool) (K L : CH i) : Outer i :=
  ⟨fun _ ↦ (present (i := i) order forwardFamily reverseFamily).middle (K, L)⟩
'''
    for n in (1,2,4,8):
      for v,h in (("Slow","middlePair"),("Fast","middlePairDef")):
        T=" × ".join(f"Section ({h} {i} order (K {i}) (L {i}))" for i in range(n)); V=", ".join(f"zeroSection ({h} {i} order (K {i}) (L {i}))" for i in range(n))
        s+=f"def zero{v}{n} (order : Bool) (K L : ∀ i, CH i) : {T} := ({V})\n"
    s+="#print axioms zeroSlow8\nend ZeroDiagram\n"
    open(f"Indexed{base}.lean","w").write(s)
    p=open("harness/template.lean.txt").read().replace("PilotRichBoth2",f"Indexed{base}").replace("#[``ZeroDiagram.pilotSlow, ``ZeroDiagram.pilotFast]","#["+", ".join(f"``ZeroDiagram.zero{v}{n}" for n in (1,2,4,8) for v in ("Slow","Fast"))+"]")
    open(f"harness/ProbeIndexed{base}.lean","w").write(p)
for b in ("Rich","Four"): conv(b)
