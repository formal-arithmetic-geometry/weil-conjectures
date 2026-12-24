/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Init
public meta import Lean.Elab.Tactic.Rewrite
public meta import Lean.Meta.CongrTheorems

/-!
# Closing goals along congruence proofs checked leaf by leaf

`congr_exact h`, `congr_rfl` and `congr_erw h` are versions of `exact h`, `rfl` and `erw [h]` for
terms which agree up to the spelling of objects, functors and instances inside large composites
(for instance in derived categories).

The kernel compares two such terms `f a₁ … aₙ` and `f b₁ … bₙ` by unfolding as soon as `f` is a
projection (`Quiver.Hom`, `CategoryStruct.comp`, `Functor.obj`, …) and the arguments are not
syntactically equal: it then reduces the instances to constructors, which takes seconds and
gigabytes on derived categories, even when each pair `aᵢ`, `bᵢ` is definitionally equal in
milliseconds. These tactics build instead a proof of `HEq a b` by congruence along the common
application structure of `a` and `b` (`Mathlib.Tactic.CongrTransport.heqProof`): every pair of
applications with the same head and arity is compared argument by argument, the objects
`(F ⋙ G).obj X` and `(𝟭 C).obj X` (and the analogous morphisms) are rewritten by `Functor.comp_obj`
and `Functor.id_obj`, and the remaining leaves are closed by proof irrelevance or by `HEq.refl`,
after checking them with the kernel. The kernel then only checks small leaves.

Unlike `transport_exact`, the descent is not gated by an elaborator-side definitional equality
check, and the proof is not sealed as an auxiliary theorem: the declaration using it typically
already contains the large types, and checking them again in an auxiliary theorem only adds cost.
-/

public meta section

open Lean Meta Elab Tactic

namespace Mathlib.Tactic.CongrTransport

/-- Whether the kernel accepts `a` and `b` as definitionally equal. -/
def kernelIsDefEq (a b : Expr) : MetaM Bool := do
  match Kernel.isDefEq (← getEnv) (← getLCtx) a b with
  | .ok r => pure r
  | .error _ => pure false

/-- One rewriting step of `(F ⋙ G).obj X`, `(𝟭 C).obj X`, `(F ⋙ G).map f` or `(𝟭 C).map f` to
`G.obj (F.obj X)`, `X`, `G.map (F.map f)` or `f`, with its proof. -/
def normStep (e : Expr) : MetaM (Option (Expr × Expr)) := do
  try
    let rhs (p : Expr) : MetaM (Option (Expr × Expr)) := do
      let some (_, _, r) := (← inferType p).eq? | return none
      return some (r, p)
    if e.isAppOfArity `CategoryTheory.Functor.obj 6 then
      let F := e.getArg! 4
      if F.isAppOfArity `CategoryTheory.Functor.comp 8 then
        return ← rhs (← mkAppM `CategoryTheory.Functor.comp_obj
          #[F.getArg! 6, F.getArg! 7, e.getArg! 5])
      if F.isAppOfArity `CategoryTheory.Functor.id 2 then
        return ← rhs (← mkAppM `CategoryTheory.Functor.id_obj #[e.getArg! 5])
    if e.isAppOfArity `CategoryTheory.Functor.map 8 then
      let F := e.getArg! 4
      if F.isAppOfArity `CategoryTheory.Functor.comp 8 then
        return ← rhs (← mkAppM `CategoryTheory.Functor.comp_map
          #[F.getArg! 6, F.getArg! 7, e.getArg! 7])
      if F.isAppOfArity `CategoryTheory.Functor.id 2 then
        return ← rhs (← mkAppM `CategoryTheory.Functor.id_map #[e.getArg! 7])
    return none
  catch _ => return none

/-- Rewrite `e` by the equation `p : ∀ xs, l = r` if `e` is an instance of `l` (matched with
reducible transparency, with the same head), returning the instance of `r` and its proof. -/
def rewriteStep (p e : Expr) : MetaM (Option (Expr × Expr)) := do
  let (mvs, _, ty) ← forallMetaTelescopeReducing (← inferType p)
  let some (_, l, r) := ty.eq? | return none
  unless l.getAppFn == e.getAppFn && l.getAppNumArgs == e.getAppNumArgs do return none
  unless ← (try withReducible (isDefEq l e) catch _ => pure false) do return none
  let r ← instantiateMVars r
  let pf ← instantiateMVars (mkAppN p mvs)
  if r.hasExprMVar || pf.hasExprMVar then return none
  return some (r, pf)

/-- The data of `heqProof`: the given equations, the proofs found for pairs of terms, and the
congruence lemmas. -/
structure Caches where
  /-- Given equations `∀ xs, l = r`, used as rewriting rules on either side. -/
  eqns : Array Expr := #[]
  /-- The proofs of `HEq a b` already found (`none` if there is none). -/
  proofs : IO.Ref (Std.HashMap (Expr × Expr) (Option Expr))
  /-- The congruence lemmas of the heads, by head and arity. -/
  lemmas : IO.Ref (Std.HashMap (Expr × Nat) CongrTheorem)

/-- The congruence lemma of `f` applied to `n` arguments. -/
def hcongrLemma (c : Caches) (f : Expr) (n : Nat) : MetaM CongrTheorem := do
  if let some l := (← c.lemmas.get)[(f, n)]? then return l
  let l ← match f with
    | .const name ls => do
      match ← mkHCongrWithArityForConst? name ls n with
      | some l => pure l
      | none => mkHCongrWithArity f n
    | _ => mkHCongrWithArity f n
  c.lemmas.modify (·.insert (f, n) l)
  return l

/-- Whether `a` and `b` have the same head, up to universe levels. -/
def sameHead (a b : Expr) : MetaM Bool := do
  if a == b then return true
  match a, b with
  | .const n₁ l₁, .const n₂ l₂ =>
    if n₁ == n₂ && l₁.length == l₂.length then
      (l₁.zip l₂).allM fun (u, v) => isLevelDefEq u v
    else return false
  | _, _ => return false

mutual

/-- A proof of `HEq a b`, by congruence along the common application structure of `a` and `b`,
or `none`. Applications with the same head and arity are compared argument by argument; the
objects and morphisms of composites and identities of functors are rewritten by `normStep`; the
leaves are closed by `HEq.refl` (if the kernel accepts them) or by proof irrelevance. -/
partial def heqProof (c : Caches) (a b : Expr) : MetaM (Option Expr) := do
  let a := a.consumeMData
  let b := b.consumeMData
  if a == b then return some (← mkHEqRefl a)
  if let some p := (← c.proofs.get)[(a, b)]? then return p
  let r ← match ← (try heqProofCongr c a b catch _ => pure none) with
    | some p => pure (some p)
    | none =>
      match ← heqProofNorm c a b with
      | some p => pure (some p)
      | none =>
        if ← kernelIsDefEq a b then pure (some (← mkHEqRefl a))
        else if (← isProof a) && (← isProof b) then
          pure (some (mkApp4 (mkConst ``proof_irrel_heq) (← inferType a) (← inferType b) a b))
        else pure none
  c.proofs.modify (·.insert (a, b) r)
  return r

/-- `heqProof` for two applications with the same head and arity, argument by argument. -/
partial def heqProofCongr (c : Caches) (a b : Expr) : MetaM (Option Expr) := do
  let as := a.getAppArgs
  let bs := b.getAppArgs
  unless as.size == bs.size && as.size > 0 do return none
  unless ← sameHead a.getAppFn b.getAppFn do return none
  let lem ← hcongrLemma c a.getAppFn as.size
  let mut args : Array Expr := #[]
  for i in [:as.size] do
    let some h ← heqProof c as[i]! bs[i]! | return none
    let h ← if lem.argKinds[i]? == some .eq then
        (if as[i]! == bs[i]! then mkEqRefl as[i]! else do
          let α ← inferType as[i]!
          pure (mkApp4 (mkConst ``eq_of_heq [← getLevel α]) α as[i]! bs[i]! h))
      else pure h
    args := args.push as[i]! |>.push bs[i]! |>.push h
  return some (mkAppN lem.proof args)

/-- `heqProof` after rewriting one side by a given equation or by `normStep`. -/
partial def heqProofNorm (c : Caches) (a b : Expr) : MetaM (Option Expr) := do
  for p in c.eqns do
    if let some (a', pa) ← rewriteStep p a then
      if let some h ← heqProof c a' b then
        return some (← mkHEqTrans (← mkAppM ``heq_of_eq #[pa]) h)
    if let some (b', pb) ← rewriteStep p b then
      if let some h ← heqProof c a b' then
        return some (← mkHEqTrans h (← mkHEqSymm (← mkAppM ``heq_of_eq #[pb])))
  if let some (a', pa) ← normStep a then
    if let some h ← heqProof c a' b then
      return some (← mkHEqTrans (← mkAppM ``heq_of_eq #[pa]) h)
  if let some (b', pb) ← normStep b then
    if let some h ← heqProof c a b' then
      return some (← mkHEqTrans h (← mkHEqSymm (← mkAppM ``heq_of_eq #[pb])))
  return none

end

/-- A proof of `A = B` for two propositions, along `heqProof` with the equations `eqns`. -/
def propEqProof (A B : Expr) (eqns : Array Expr := #[]) : MetaM Expr := do
  let c : Caches := { eqns, proofs := ← IO.mkRef {}, lemmas := ← IO.mkRef {} }
  let some h ← heqProof c A B
    | throwError "no congruence proof of{indentExpr A}\n=={indentExpr B}"
  return mkApp4 (mkConst ``eq_of_heq [1]) (mkSort 0) A B h

/-- Elaborate the equations `eᵢ` of `using e₁, …, eₙ` (possibly universally quantified). -/
def elabEqns (es : Array Term) : TacticM (Array Expr) :=
  es.mapM fun e => do
    let p ← instantiateMVars (← elabTerm e none (mayPostpone := true))
    let (_, _, ty) ← forallMetaTelescopeReducing (← inferType p)
    unless ty.isEq do throwError "congr_exact: {p} is not an equation"
    return p

/-- `congr_exact h` closes the goal by `h`, whose type agrees with the goal up to definitional
equality, along a congruence proof whose leaves are small (`heqProof`).
`congr_exact h using e₁, …, eₙ` also rewrites, on either side, the subterms which are the left
sides of the equations `eᵢ` by their right sides. -/
elab "congr_exact " h:term eqs:(" using " term,+)? : tactic => withMainContext do
  let g ← getMainGoal
  let B ← instantiateMVars (← g.getType)
  let eqns ← match eqs with
    | some eqs => elabEqns (eqs.raw[1].getSepArgs.map (⟨·⟩))
    | none => pure #[]
  let a ← elabTerm h none
  Term.synthesizeSyntheticMVarsNoPostponing
  let a ← instantiateMVars a
  let A ← instantiateMVars (← inferType a)
  if A == B then
    g.assign a
  else
    g.assign (mkApp4 (mkConst ``Eq.mp [.zero]) A B (← propEqProof A B eqns) a)
  replaceMainGoal []

/-- `congr_rfl` closes a goal `l = r`, for `l` and `r` definitionally equal, along a congruence
proof whose leaves are small (`heqProof`). -/
elab "congr_rfl" : tactic => withMainContext do
  let g ← getMainGoal
  let some (α, l, r) := (← whnfR (← instantiateMVars (← g.getType))).eq?
    | throwError "congr_rfl: the goal is not an equation"
  let c : Caches := { proofs := ← IO.mkRef {}, lemmas := ← IO.mkRef {} }
  let some h ← heqProof c l r
    | throwError "congr_rfl: no congruence proof of{indentExpr l}\n=={indentExpr r}"
  g.assign (mkApp4 (mkConst ``eq_of_heq [← getLevel α]) α l r h)
  replaceMainGoal []

/-- `congr_erw h` (or `congr_erw ← h`) rewrites the goal by the equation `h`, like `erw [h]`, and
proves the equality of the goal with the instance of the pattern found by the rewrite along a
congruence proof whose leaves are small (`heqProof`), instead of leaving it to the kernel. -/
elab "congr_erw " rev:("← ")? h:term : tactic => withMainContext do
  let g ← getMainGoal
  let e ← elabTerm h none
  let goal ← instantiateMVars (← g.getType)
  let r ← g.rewrite goal e (symm := rev.isSome) (config := { transparency := .default })
  let eqPf ← instantiateMVars r.eqProof
  let some (_, goal', _) := (← instantiateMVars (← inferType eqPf)).eq?
    | throwError "congr_erw: the rewrite did not produce an equation"
  let eqPf ← if goal' == goal then pure eqPf else
    mkEqTrans (← propEqProof goal goal') eqPf
  let g' ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars r.eNew)
  g.assign (← mkEqMPR eqPf g')
  replaceMainGoal (g'.mvarId! :: r.mvarIds)

end Mathlib.Tactic.CongrTransport
