import WeilConjectures.CategoryTheory.DerivedCategory.Complete.Defs

open CategoryTheory Limits MonoidalCategory Opposite

universe w v' u' u

namespace HistoricalR2

noncomputable def oldForm {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C] (J : GrothendieckTopology C) {R : Type (u + 1)} [CommRing R]
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :=
  tensorLeft K


noncomputable instance (priority := 100000) abelianSheafModuleCat {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
    (J : GrothendieckTopology C) (R : Type (u + 1)) [CommRing R] : Abelian (Sheaf J (ModuleCat.{u + 1} R)) := sheafIsAbelian
noncomputable instance (priority := 100000) monoidalSheafModuleCat {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
    (J : GrothendieckTopology C) (R : Type (u + 1)) [CommRing R] : MonoidalCategory (Sheaf J (ModuleCat.{u + 1} R)) :=
  GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall _ _
noncomputable instance (priority := 100000) braidedSheafModuleCat {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
    (J : GrothendieckTopology C) (R : Type (u + 1)) [CommRing R] : BraidedCategory (Sheaf J (ModuleCat.{u + 1} R)) :=
  GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall _ _


noncomputable def newForm {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C] (J : GrothendieckTopology C) {R : Type (u + 1)} [CommRing R]
    (K : DerivedCategory (Sheaf J (ModuleCat.{u + 1} R))) :=
  tensorLeft K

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
  let some (.defnInfo a) := env.find? `HistoricalR2.oldForm | throwError "old"
  let some (.defnInfo b) := env.find? `HistoricalR2.newForm | throwError "new"
  -- write every abstracted proof as its body, so that only the instances differ
  let raw (e : Expr) : Expr := e.replace fun s => match s.getAppFn with
    | .const n ls => if (`HistoricalR2.oldForm).isPrefixOf n || (`HistoricalR2.newForm).isPrefixOf n then
        match env.find? n with
        | some (.thmInfo t) => some ((t.value.instantiateLevelParams t.levelParams ls).beta s.getAppArgs)
        | _ => none else none
    | _ => none
  let x := raw a.value; let y := raw (b.value.instantiateLevelParams b.levelParams (a.levelParams.map .param))
  outLn s!"equal terms {x == y}; new uses {(y.getUsedConstants.filter fun c => (`HistoricalR2).isPrefixOf c).toList}"
  match Lean.Kernel.isDefEq env {} x y with
  | .ok b => outLn s!"RESULT {b}"
  | .error _ => outLn "RESULT error"
