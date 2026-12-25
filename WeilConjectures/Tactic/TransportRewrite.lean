/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Tactic.TransportExact
public meta import Lean.Meta.Tactic.Rewrite
public meta import Lean.Elab.Tactic.Rewrite

/-!

# Rewriting with an equation whose left side is spelled differently from the goal

`transport_rw [h₁, ← h₂, …]` rewrites the goal with the equations `hᵢ` like `rw`, but in a way
that keeps the kernel check cheap when the left side `l` of `h : l = r` only matches the subterm
`s` of the goal up to the spelling of instances or objects (for instance two instance paths to the
abelian structure of a category of sheaves, inside large composites of derived functors).

`rw [h]` abstracts `s` in the goal and casts along `h`: the kernel then has to identify `l` with
`s` inside the whole motive, and may unfold the large terms around a difference before reaching
it. `transport_rw [h]` instead rewrites with `s = r`, proved from `h` and a congruence proof of
`HEq s l` built along the common structure of `s` and `l`
(`Mathlib.Tactic.TransportExact.heqProof`), whose leaves are small. The motive of the rewrite is
then syntactically the goal.

As for `rw`, the first subterm of the goal (in the traversal order of `kabstract`) which is
definitionally equal to `l` with reducible transparency (default transparency for
`transport_erw`) is rewritten, together with all the
occurrences of it. Universally quantified equations (e.g. `reassoc_of% h`) are instantiated by
this matching.

-/

public meta section

open Lean Meta Elab Tactic Mathlib.Tactic.TransportExact

namespace Mathlib.Tactic.TransportRewrite

/-- The first subterm of `e` without loose bound variables which is definitionally equal to `p`
with transparency `t`, visiting the children of a term before the term itself (as
`kabstract` does). The metavariables of `p` are assigned by the matching. -/
partial def findInstance (e p : Expr) (t : TransparencyMode) : MetaM (Option Expr) := do
  let pHead := p.toHeadIndex
  let pArgs := p.headNumArgs
  -- the goal is a DAG with a lot of sharing: visit each subterm once
  let visited ← IO.mkRef ({} : Std.HashSet Expr)
  let rec visit (e : Expr) : MetaM (Option Expr) := do
    if (← visited.get).contains e then return none
    visited.modify (·.insert e)
    let children := match e with
      | .app f a => #[f, a]
      | .lam _ d b _ | .forallE _ d b _ => #[d, b]
      | .letE _ t v b _ => #[t, v, b]
      | .mdata _ b | .proj _ _ b => #[b]
      | _ => #[]
    for c in children do
      if let some s ← visit c then return some s
    if !e.hasLooseBVars && e.toHeadIndex == pHead && e.headNumArgs == pArgs then
      if ← withTransparency t (isDefEq e p) then
        return some e
    return none
  visit e

/-- Rewrite the main goal with `h`, from right to left if `symm`. -/
def transportRewrite (h : Expr) (symm : Bool) (t : TransparencyMode) : TacticM Unit :=
    withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  let (newMVars, _, heq) ← forallMetaTelescopeReducing (← instantiateMVars (← inferType h))
  let h := mkAppN h newMVars
  let some (α, l, r) := (← whnfR heq).eq? | throwError "transport_rw: {heq} is not an equation"
  let (h, l, r) ← if symm then pure (← mkEqSymm h, r, l) else pure (h, l, r)
  let some s ← findInstance target l t
    | throwError "transport_rw: did not find an instance of the pattern{indentExpr l}"
  -- the instances of `h` postponed at elaboration are now determined by the matching
  Term.synthesizeSyntheticMVarsNoPostponing
  let h ← instantiateMVars h
  let l ← instantiateMVars l
  let r ← instantiateMVars r
  let α ← instantiateMVars α
  if r.hasExprMVar then throwError "transport_rw: unassigned metavariables in{indentExpr r}"
  -- `hs : s = r`
  let hs ← if s == l then pure h else do
    let e ← heqProof (← IO.mkRef {}) s l
    let u ← getLevel α
    mkEqTrans (mkApp4 (mkConst ``eq_of_heq [u]) α s l e) h
  let res ← g.rewrite target hs
  let g' ← g.replaceTargetEq res.eNew res.eqProof
  replaceMainGoal (g' :: res.mvarIds)

/-- Rewrite the main goal with the rules of `s`, matching with transparency `t`. -/
def transportRewriteSeq (s : TSyntax ``Lean.Parser.Tactic.rwRuleSeq) (t : TransparencyMode) :
    TacticM Unit := do
  for rule in s.raw[1].getSepArgs do
    let symm := !rule[0].isNone
    withMainContext do
      let e : Term := TSyntax.mk rule[1]
      Term.withSynthesize do
        let h ← elabTerm e none (mayPostpone := true)
        transportRewrite h symm t

/-- `transport_rw [h₁, ← h₂, …]` rewrites the goal with the equations `hᵢ`, like `rw` (without
closing the goal by `rfl`), along congruence proofs with small leaves between the left sides of the
`hᵢ` and the subterms of the goal they match up to instances. -/
elab "transport_rw " s:Lean.Parser.Tactic.rwRuleSeq : tactic => transportRewriteSeq s .reducible

/-- `transport_erw [h₁, ← h₂, …]` is `transport_rw` matching the left sides of the `hᵢ` with the
subterms of the goal with default transparency, like `erw`. -/
elab "transport_erw " s:Lean.Parser.Tactic.rwRuleSeq : tactic => transportRewriteSeq s .default

end Mathlib.Tactic.TransportRewrite
