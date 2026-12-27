import WeilConjectures.CategoryTheory.DerivedCategory.Complete.Defs

open CategoryTheory Limits MonoidalCategory Opposite

universe w v' u' u

namespace HistoricalR2

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) {R : Type (u + 1)} [CommRing R] (I : Ideal R)

set_option debug.skipKernelTC true in
noncomputable def realInlineCone
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    Cone (DerivedCategory.quotPowFunctor J I ⋙ tensorLeft K) :=
  ((tensorLeft K).mapCone (DerivedCategory.quotPowCone J I)).extend (ρ_ K).inv

end HistoricalR2

namespace SDT
variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) {R : Type (u + 1)} [CommRing R]

set_option debug.skipKernelTC true in
theorem probe (K L : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :
    @tensorObj (DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) _ inferInstance K L =
    @tensorObj (DerivedMonoidal DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Sheaf J (ModuleCat.{u + 1} R)) (ComplexShape.up ℤ))) _ inferInstance K L := rfl
end SDT


namespace Alt
open CategoryTheory
variable {C : Type*} [Category* C] [Preadditive C]

/-- The group transported along `homEquiv`, nothing replaced. -/
@[implicit_reducible] def inherited (Z : ObjectProperty C) : Preadditive Z.FullSubcategory where
  homGroup P Q := InducedCategory.homEquiv.addCommGroup
  add_comp _ _ _ _ _ _ := by ext; apply Preadditive.add_comp
  comp_add _ _ _ _ _ _ := by ext; apply Preadditive.comp_add

/-- `zero` is replaced by the zero that the transported group already has. -/
@[implicit_reducible] def sameZero (Z : ObjectProperty C) : Preadditive Z.FullSubcategory where
  homGroup P Q := {
      zero := (InducedCategory.homEquiv.addCommGroup : AddCommGroup (P ⟶ Q)).toAddGroup.toSubNegMonoid.toAddMonoid.toZero.zero
      __ := (InducedCategory.homEquiv.addCommGroup : AddCommGroup (P ⟶ Q)) }
  add_comp _ _ _ _ _ _ := by ext; apply Preadditive.add_comp
  comp_add _ _ _ _ _ _ := by ext; apply Preadditive.comp_add

/-- All operations are written with `homMk`; nothing is inherited. -/
@[implicit_reducible] def direct (Z : ObjectProperty C) : Preadditive Z.FullSubcategory where
  homGroup P Q := {
      add f g := Z.homMk (f.hom + g.hom)
      zero := Z.homMk 0
      neg f := Z.homMk (-f.hom)
      sub f g := Z.homMk (f.hom - g.hom)
      nsmul n f := Z.homMk (n • f.hom)
      zsmul n f := Z.homMk (n • f.hom)
      add_assoc _ _ _ := by ext; exact add_assoc _ _ _
      zero_add _ := by ext; exact zero_add _
      add_zero _ := by ext; exact add_zero _
      add_comm _ _ := by ext; exact add_comm _ _
      neg_add_cancel _ := by ext; exact neg_add_cancel _
      sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
      nsmul_zero _ := by ext; exact zero_nsmul _
      nsmul_succ _ _ := by ext; exact succ_nsmul _ _
      zsmul_zero' _ := by ext; exact zero_zsmul _
      zsmul_succ' _ _ := by ext; exact SubNegMonoid.zsmul_succ' _ _
      zsmul_neg' _ _ := by ext; exact SubNegMonoid.zsmul_neg' _ _ }
  add_comp _ _ _ _ _ _ := by ext; apply Preadditive.add_comp
  comp_add _ _ _ _ _ _ := by ext; apply Preadditive.comp_add

section
variable (Z : ObjectProperty C)
example : inherited Z = Preadditive.fullSubcategory Z := rfl
example : sameZero Z = Preadditive.fullSubcategory Z := rfl
example : direct Z = Preadditive.fullSubcategory Z := rfl
end
end Alt

run_meta do
  let env ← Lean.getEnv
  for n in [`CategoryTheory.Preadditive.fullSubcategory, `Alt.inherited, `Alt.sameZero, `Alt.direct] do
    let some (.defnInfo d) := env.find? n | throwError "no {n}"
    Lean.logInfo m!"{n} {d.levelParams} {match d.hints with | .regular n => toString n | .abbrev => "abbrev" | .opaque => "opaque"} : {d.type}"

open Lean Meta

@[extern "lean_kq_last"] opaque kqLast (n : Nat) : Nat × Nat
@[extern "lean_kq_captured"] opaque kqCaptured (u : Unit) : Option (Expr × Expr × LocalContext)
@[extern "lean_kq_seq"] opaque kqSeq (env : Environment) (lctx : LocalContext) (warm first : Bool)
  (a b c d : Expr) : Except Kernel.Exception Bool

def outLn {m : Type → Type} [Monad m] [MonadLiftT IO m] (t : String) : m Unit := do
  let p := ((← (IO.getEnv "KQ_LOG" : IO _)).getD "/dev/null")
  (do let h ← IO.FS.Handle.mk p .append; h.putStrLn t : IO Unit)

/-- Replace the abstracted proof `realInlineCone._proof_i` by its body. -/
def unabs (env : Environment) (is : List String) (e : Expr) : Expr :=
  e.replace fun s => match s.getAppFn with
    | .const n ls =>
      if (`HistoricalR2.realInlineCone).isPrefixOf n && is.any (fun i => n.toString.endsWith ("_proof_" ++ i)) then
        match env.find? n with
        | some (.thmInfo t) =>
          let as := s.getAppArgs
          if as.size ≥ t.value.getNumHeadLambdas then some ((t.value.instantiateLevelParams t.levelParams ls).beta as) else none
        | _ => none
      else none
    | _ => none

def head (e : Expr) : String := match e.getAppFn with
  | .const n _ => s!"{n}/{e.getAppNumArgs}" | .fvar _ => "fvar" | .proj n i _ => s!"proj {n}.{i}" | .lam .. => "fun" | .forallE .. => "forall" | _ => "?"

/-- Positions of the first occurrence of an abstracted proof, as a path of heads and argument indices. -/
partial def pathTo (sfx : String) (e : Expr) : Option (List String) :=
  if (e.find? fun x => x.isConst && (`HistoricalR2.realInlineCone).isPrefixOf x.constName! && x.constName!.toString.endsWith sfx).isNone then none else
  match e with
  | .const n _ => some [n.toString]
  | .app .. =>
    let as := e.getAppArgs
    match pathTo sfx e.getAppFn with
    | some p => some p
    | none => Id.run do
      for h : i in [0:as.size] do
        if let some p := pathTo sfx as[i] then return some (s!"{head e}[{i}]" :: p)
      return none
  | .lam _ t b _ | .forallE _ t b _ => (pathTo sfx t).map ("binder type" :: ·) <|> (pathTo sfx b).map ("body" :: ·)
  | .letE _ t v b _ => (pathTo sfx t).map ("let type" :: ·) <|> (pathTo sfx v).map ("let value" :: ·) <|> pathTo sfx b
  | .mdata _ b => pathTo sfx b
  | .proj s i b => (pathTo sfx b).map (s!"proj {s}.{i}" :: ·)
  | _ => none

def countOcc (sfx : String) (e : Expr) : Nat := Id.run do
  let mut n := 0
  for c in e.getUsedConstants do if (`HistoricalR2.realInlineCone).isPrefixOf c && c.toString.endsWith sfx then n := n + 1
  return n

run_meta do
  let env ← getEnv
  let w := (← IO.getEnv "KQ_WHAT").getD "dcc"
  if w == "info" then
    for c in env.constants.map₂.toList do
      if (`HistoricalR2.realInlineCone).isPrefixOf c.1 then
        let v := match c.2 with | .thmInfo t => some t.value | _ => none
        outLn s!"== {c.1} : {← ppExpr c.2.type}"
        if let some v := v then outLn s!"   := {← ppExpr v}"
  else if w == "dcc" then
    let some (ConstantInfo.defnInfo d) := env.find? `HistoricalR2.realInlineCone | throwError "no decl"
    let .ok ty := Lean.Kernel.check env {} d.value | throwError "check"
    match Lean.Kernel.isDefEq env {} ty d.type with
    | .ok b => outLn s!"RESULT {b}"
    | .error _ => outLn "RESULT error"
  else
    let some ci := env.find? `SDT.probe | throwError "none"
    forallTelescope ci.type fun _ t => do
      let some (_, a, b) := t.eq? | throwError "eq"
      match Lean.Kernel.isDefEq env (← getLCtx) a b with
      | .ok b => outLn s!"RESULT {b}"
      | .error _ => outLn "RESULT error"
