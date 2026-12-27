import WeilConjectures.CategoryTheory.DerivedCategory.Complete.Defs

open CategoryTheory Limits MonoidalCategory Opposite

universe w v' u' u

namespace HistoricalR2

@[implicit_reducible] noncomputable instance (priority := 100000) abelianSheafModuleCat {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
    (J : GrothendieckTopology C) (R : Type (u + 1)) [CommRing R] : Abelian (Sheaf J (ModuleCat.{u + 1} R)) := sheafIsAbelian
@[implicit_reducible] noncomputable instance (priority := 100000) monoidalSheafModuleCat {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
    (J : GrothendieckTopology C) (R : Type (u + 1)) [CommRing R] : MonoidalCategory (Sheaf J (ModuleCat.{u + 1} R)) :=
  GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall _ _
@[implicit_reducible] noncomputable instance (priority := 100000) braidedSheafModuleCat {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
    (J : GrothendieckTopology C) (R : Type (u + 1)) [CommRing R] : BraidedCategory (Sheaf J (ModuleCat.{u + 1} R)) :=
  GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall _ _

variable (X : AlgebraicGeometry.Scheme.{u}) {R : Type (u + 1)} [CommRing R] (I : Ideal R)

set_option debug.skipKernelTC true in
noncomputable def shQuotPowCone : Cone (Sheaf.quotPowFunctor X.smallEtaleTopology I) := (constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} R)).mapCone (Ideal.quotPowCone I)
set_option debug.skipKernelTC true in
noncomputable def quotPowFunctor : ℕᵒᵖ ⥤ DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R)) :=
  Sheaf.quotPowFunctor X.smallEtaleTopology I ⋙ DerivedCategory.singleFunctor _ 0
set_option debug.skipKernelTC true in
noncomputable def quotPowCone : Cone (quotPowFunctor X I) :=
  ((DerivedCategory.singleFunctor _ 0).mapCone (shQuotPowCone X I)).extend (DerivedCategory.εSingleFunctorZero _)
set_option debug.skipKernelTC true in
noncomputable def realInlineCone (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R))) :
    Cone (quotPowFunctor X I ⋙ tensorLeft K) :=
  ((tensorLeft K).mapCone (quotPowCone X I)).extend (ρ_ K).inv

end HistoricalR2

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
  do
    let some (ConstantInfo.defnInfo d) := env.find? `HistoricalR2.realInlineCone | throwError "no decl"
    let al := ((← IO.getEnv "KQ_ALIGN").getD "").splitOn "," |>.filter (· ≠ "")
    let d := { d with value := unabs env al d.value }
    let mut occ := ""
    for i in ["1","2","3","4","5","6"] do
      let k := `HistoricalR2.realInlineCone
      if (d.value.find? fun x => x.isConst && k.isPrefixOf x.constName! && x.constName!.toString.endsWith ("_proof_" ++ i)).isSome then
        occ := occ ++ s!" P{i}:{(pathTo ("_proof_" ++ i) d.value).getD []}"
    outLn s!"ALIGN {al} OCC {occ}"
    let .ok ty := Lean.Kernel.check env {} d.value | throwError "check"
    match Lean.Kernel.isDefEq env {} ty d.type with
    | .ok b => outLn s!"RESULT {b}"
    | .error _ => outLn "RESULT error"
