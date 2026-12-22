#!/usr/bin/env python3
"""Generate the explicitly unrolled Step 2 calibration cases."""

from pathlib import Path
import sys

OUT = Path(__file__).resolve().parent
BASE = {
    "Rich": "NaturalRich",
    "Four": "NaturalFour",
}
LAYOUTS = {
    "repeated": lambda i: (0, 0),
    "source": lambda i: (i, 0),
    "target": lambda i: (0, i),
    "both": lambda i: (i, i),
}


def nested(items, sep):
    if len(items) == 1:
        return items[0]
    return f"({items[0]} {sep} {nested(items[1:], sep)})"


def make_case(base, layout, n):
    tag = f"Pilot{base}{layout.capitalize()}{n}"
    ends = [LAYOUTS[layout](i) for i in range(n)]
    def part(kind, i, j):
        helper = "middlePair" if kind == "Slow" else "middlePairDef"
        return f"{helper} order (K {i}) (L {j})"
    def section(kind, i, j):
        return f"Section ({part(kind, i, j)})"
    def value(kind, i, j):
        return f"zeroSection ({part(kind, i, j)})"
    lines = [
        f"-- Generated calibration: {base}, {layout}, {n} blocks.",
        f"import {BASE[base]}",
        "",
        "namespace ZeroDiagram",
        "",
        "abbrev middlePair [ZM] (order : Bool) (K L : CH) : Outer :=",
        "  ⟨fun _ ↦ (present order forwardFamily reverseFamily).middle (K, L)⟩",
        "",
        "def middlePairDef [ZM] (order : Bool) (K L : CH) : Outer :=",
        "  ⟨fun _ ↦ (present order forwardFamily reverseFamily).middle (K, L)⟩",
        "",
    ]
    for kind in ("Slow", "Fast"):
        ty = nested([section(kind, i, j) for i, j in ends], "×")
        val = nested([value(kind, i, j) for i, j in ends], ",")
        lines += [
            f"def pilot{kind} (order : Bool) (K L : Nat → CH) :",
            f"    {ty} :=",
            f"  {val}",
            "",
        ]
    lines += [
        "#print axioms ZeroDiagram.pilotSlow",
        "#print axioms ZeroDiagram.pilotFast",
        "",
        "end ZeroDiagram",
        "",
    ]
    (OUT / "calibration" / f"{tag}.lean").write_text("\n".join(lines))
    probe = f'''import Lean
import {tag}
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for name in #[``ZeroDiagram.pilotSlow, ``ZeroDiagram.pilotFast] do
    let some (.defnInfo info) := env.find? name | continue
    let .ok inferred := Kernel.check env .empty info.value | logError "check"
    let auxs := inferred.getUsedConstants.filter fun n =>
      (n.toString.splitOn "_proof_").length > 1
    let aligned := inferred.replace fun t =>
      match t with
      | .const n _ => if auxs.contains n then
          (env.find? n).get!.value? (allowOpaque := true) else none
      | _ => none
    for label in #["throwaway", "H", "aligned"] do
      let e := if label == "aligned" then aligned else inferred
      let t0 ← liftIO IO.getNumHeartbeats
      let n0 ← liftIO IO.monoNanosNow
      let r : Bool := match Kernel.isDefEq env .empty e info.type with
        | .ok b => b
        | .error _ => false
      let n1 ← liftIO IO.monoNanosNow
      let t1 ← liftIO IO.getNumHeartbeats
      unless r do logError "not defeq"
      logInfo m!"{{name}} {{label}} structural={{e == info.type}} HB={{t1-t0}} ns={{n1-n0}} aux={{auxs.size}}"
'''
    (OUT / "harness" / f"Probe{tag}.lean").write_text(probe)


def main():
    (OUT / "calibration").mkdir(exist_ok=True)
    (OUT / "harness").mkdir(exist_ok=True)
    for base in BASE:
        for layout in LAYOUTS:
            for n in (1, 2, 4, 8) if base == "Rich" else (1, 4, 8):
                make_case(base, layout, n)


if __name__ == "__main__":
    main()
