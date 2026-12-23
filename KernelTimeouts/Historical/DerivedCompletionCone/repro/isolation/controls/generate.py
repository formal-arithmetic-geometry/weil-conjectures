"""Generate matched source variants from the published Graph pair."""
from pathlib import Path
import re
import sys

root = Path(sys.argv[1]).expanduser()
out = Path(sys.argv[2]).expanduser()
out.mkdir(parents=True, exist_ok=True)


def replace(s, old, new):
    count = s.count(old)
    if count != 1:
        raise ValueError((old[:80], count))
    return s.replace(old, new)


def variants(s):
    yield "base", s
    yield "sections_def", replace(s, "abbrev Sections (", "def Sections (")
    yield "present_abbrev", replace(s, "def present {", "abbrev present {")
    yield "present_fixed_forward", s.replace("middleObjects order (Y n)", "middleObjects .forward (Y n)").replace("middleObjects order (Y 1)", "middleObjects .forward (Y 1)")
    yield "present_fixed_reverse", s.replace("middleObjects order (Y n)", "middleObjects .reverse (Y n)").replace("middleObjects order (Y 1)", "middleObjects .reverse (Y 1)")
    yield "direct_forward", replace(s, "(present order (forwardFamily Y) (reverseFamily Y)).middle", "(forwardFamily Y).middle")
    yield "direct_reverse", replace(s, "(present order (forwardFamily Y) (reverseFamily Y)).middle", "(reverseFamily Y).middle")
    selector = "(present order (forwardFamily Y) (reverseFamily Y)).middle"
    projected = "match order with\n    | .forward => (forwardFamily Y).middle\n    | .reverse => (reverseFamily Y).middle"
    yield "select_projected", replace(s, selector, projected)
    single = replace(s, "Sections order Y 321 :=\n  zeroSections order Y 321", "Section (middleObjects order (Y 0)) :=\n  zeroSection _")
    yield "single_section", single
    cert = replace(s, "  zero_composite : compose first second = ZM.zero X\n", "")
    cert = cert.replace("    zero_composite := rfl }", "    }")
    yield "no_certificate", cert
    explicit = s.replace("    zero_composite := rfl }", "    zero_composite := Eq.refl (ZM.zero K.A) }")
    yield "explicit_certificate", explicit
    helper = "def passedZero {X Y : SH} [ZM Y] : Hom X Y := ZM.zero X\n\n"
    helper_s = replace(s, "-- The map a ↦", helper + "-- The map a ↦")
    helper_s = helper_s.replace("pair K.d (ZM.zero K.A)", "pair K.d (passedZero (X := K.A))")
    helper_s = helper_s.replace("pair (ZM.zero K.A) K.d", "pair (passedZero (X := K.A)) K.d")
    yield "zero_helper", helper_s
    yield "zero_helper_abbrev", replace(helper_s, "def passedZero {", "abbrev passedZero {")
    yield "zero_helper_no_certificate", replace(helper_s, "  zero_composite : compose first second = ZM.zero X\n", "").replace("    zero_composite := rfl }", "    }")
    yield "zero_helper_explicit_certificate", helper_s.replace("    zero_composite := rfl }", "    zero_composite := Eq.refl (ZM.zero K.A) }")
    yield "pair_abbrev", replace(s, "def pair {", "abbrev pair {")
    pointwise = replace(s, "def paEval : RawPA where\n  homGroup X Y := {", "def pointwise (X Y : SH) : G (Hom X Y) := {")
    pointwise = replace(pointwise, "  }\n\n-- The zero maps", "  }\n\ndef paEval : RawPA where\n  homGroup X Y := pointwise X Y\n\n-- The zero maps")
    yield "pointwise_def", pointwise
    yield "pointwise_abbrev", replace(pointwise, "def pointwise (", "abbrev pointwise (")
    before_g, four = s.split("structure G (A : Type) where", 1)
    for field in ["add_zero", "neg_add", "add_neg", "neg_neg"]:
        pattern = r"(?m)^  " + field + r" : ∀[^\n]*\n"
        matches = list(re.finditer(pattern, four))
        if len(matches) != 1:
            raise ValueError((field, len(matches)))
        m = matches[0]
        four = four[:m.start()] + four[m.end():]
        pattern2 = r"(?ms)^    " + field + r" := by\n.*?(?=^    (?:zero_add|add_zero|add_assoc|add_comm|neg_add|add_neg|neg_neg|interchange) := by|^  }$)"
        matches = list(re.finditer(pattern2, four))
        if len(matches) != 1:
            raise ValueError((field, len(matches)))
        m = matches[0]
        four = four[:m.start()] + four[m.end():]
    yield "four_g_laws", before_g + "structure G (A : Type) where" + four
    four_source = before_g + "structure G (A : Type) where" + four
    for keyword in ("def", "abbrev"):
        map_add = (f"{keyword} MapAdd (X Y : SH) (f : X.Carrier → Y.Carrier) : Prop :=\n"
                   "  ∀ x y, f (X.add x y) = Y.add (f x) (f y)\n\n")
        closure = replace(four_source, "structure Hom (X Y : SH) where\n",
                          map_add + "structure Hom (X Y : SH) where\n")
        closure = replace(closure,
                          "  map_add : ∀ x y, toFun (X.add x y) = Y.add (toFun x) (toFun y)",
                          "  map_add : MapAdd X Y toFun")
        closure = replace(closure, "def compose {X M Y : SH}",
                          "theorem Hom.map_add_apply {X Y : SH} (f : Hom X Y) :\n"
                          "    ∀ x y, f.toFun (X.add x y) = Y.add (f.toFun x) (f.toFun y) :=\n"
                          "  f.map_add\n\n"
                          "def compose {X M Y : SH}")
        closure = closure.replace("rw [f.map_add, g.map_add]",
                                  "try dsimp only; rw [Hom.map_add_apply f, Hom.map_add_apply g]")
        closure = closure.replace("rw [f.map_add, Y.neg_add]",
                                  "try dsimp only; rw [Hom.map_add_apply f, Y.neg_add]")
        closure = replace(closure,
                          "      try dsimp only; rw [Hom.map_add_apply f, Hom.map_add_apply g], by\n      intro x\n      change",
                          "      exact Prod.ext (Hom.map_add_apply f x y) (Hom.map_add_apply g x y), by\n      intro x\n      change")
        yield f"four_mapadd_{keyword}", closure


for tag in ("Abbrev", "Def"):
    s = (root / "visible-delay" / f"TargetsGraph{tag}.lean").read_text()
    for name, variant in variants(s):
        (out / f"{name}_{tag}.lean").write_text(variant)
