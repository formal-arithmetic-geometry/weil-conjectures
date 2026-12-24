import Lean
open Lean Meta Elab Command

/-!
When does the kernel compare whole structures to compare one field?

`Data x` has two fields that do not depend on `x` (`zero`, `obj`) and one that does (`big`).
We compare the same field of `make x` and `make (slow x)`.  `slow x` is equal to `x`, but the
kernel needs many steps to see this.  A cheap comparison means that only the field was used.
-/

structure Data where
  zero : Nat
  obj : Nat → Nat
  big : Nat → Nat

class Make where
  make : Nat → Data

instance inst : Make where
  make x := { zero := 0, obj := fun n => n, big := fun n => n + x }

def slow (x : Nat) : Nat := (List.replicate 60 0).foldl (fun a _ => a) x

def test (label : String) (a b : Expr) : MetaM Unit := do
  let env ← getEnv
  let lctx ← getLCtx
  let _ := Kernel.isDefEq env lctx a b
  let t0 ← IO.getNumHeartbeats
  let r := match Kernel.isDefEq env lctx a b with
    | .ok r => toString r
    | .error _ => "error"
  let t1 ← IO.getNumHeartbeats
  logInfo m!"{label}: {r}, {t1 - t0} HB"

run_meta
  withLocalDeclD `x (mkConst ``Nat) fun x => withLocalDeclD `n (mkConst ``Nat) fun n => do
    let make := fun (x : Expr) => mkApp2 (mkConst ``Make.make) (mkConst ``inst) x
    let y := mkApp (mkConst ``slow) x
    test "x and slow x" x y
    test "whole structures" (make x) (make y)
    test "zero of both (a bare projection)"
      (mkApp (mkConst ``Data.zero) (make x)) (mkApp (mkConst ``Data.zero) (make y))
    test "zero of one side against 0" (mkNatLit 0) (mkApp (mkConst ``Data.zero) (make y))
    test "obj of both, applied to n (a projection with an argument)"
      (mkApp2 (mkConst ``Data.obj) (make x) n) (mkApp2 (mkConst ``Data.obj) (make y) n)
    test "obj of both, not applied (a bare projection)"
      (mkApp (mkConst ``Data.obj) (make x)) (mkApp (mkConst ``Data.obj) (make y))
