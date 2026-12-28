import Lean

/-!
A compilation delay that disappears when one `abbrev` becomes a `def`: two size parameters.

For a complex A → B → Y with arrows d and e and d ≫ e = 0, the standard diagram is
A → B × Y → Y, where the first arrow is a ↦ (d a, 0) and the second is the projection.
The graph b ↦ (b, e b) maps the complex to this diagram.

`middleObjects Y` keeps only the objects B × Y.  For objects X 0, ..., X (m-1) and
Y 0, ..., Y (n-1), `canonicalSections` gives the zero section of these objects for all
m * n targets X i × Y j, as an element of a finite product of finite products.  Its type
mentions only the objects.

How to use this file:
* Compile it as it is.  `canonicalSections` is slow.
* Change `middleObjects` from `abbrev` to `def`.  `canonicalSections` becomes fast.
* Change the two numbers in `canonicalSections`, in the type and in the value.  The slow
  version makes one expensive comparison for each target, so its cost grows with the
  product m * n.
-/

namespace ZeroDiagram

-- A pointed additive object, with the laws needed for pointwise maps.
structure SH where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  neg_add : ∀ x y, neg (add x y) = add (neg x) (neg y)
  add_neg : ∀ x, add x (neg x) = zero
  neg_zero : neg zero = zero
  neg_neg : ∀ x, neg (neg x) = x
  interchange : ∀ x y z w, add (add x y) (add z w) = add (add x z) (add y w)

-- Morphisms preserve the pointed additive structure.
structure Hom (X Y : SH) where
  toFun : X.Carrier → Y.Carrier
  map_zero : toFun X.zero = Y.zero
  map_add : ∀ x y, toFun (X.add x y) = Y.add (toFun x) (toFun y)
  map_neg : ∀ x, toFun (X.neg x) = Y.neg (toFun x)

theorem Hom.ext {X Y : SH} {f g : Hom X Y} (h : f.toFun = g.toFun) : f = g := by
  cases f with
  | mk f hf ha hn =>
    cases g with
    | mk g hg ga gn =>
      cases h
      rfl

theorem Hom.ext' {X Y : SH} {f g : Hom X Y} (h : ∀ x, f.toFun x = g.toFun x) : f = g :=
  Hom.ext (funext h)

def compose {X M Y : SH} (f : Hom X M) (g : Hom M Y) : Hom X Y :=
  ⟨fun x ↦ g.toFun (f.toFun x), by rw [f.map_zero, g.map_zero],
    fun x y ↦ by rw [f.map_add, g.map_add],
    fun x ↦ by rw [f.map_neg, g.map_neg]⟩

-- An additive structure on a type of morphisms.
structure G (A : Type) where
  zero : A
  add : A → A → A
  neg : A → A
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  neg_add : ∀ x y, neg (add x y) = add (neg x) (neg y)
  add_neg : ∀ x, add x (neg x) = zero
  neg_neg : ∀ x, neg (neg x) = x
  interchange : ∀ x y z w, add (add x y) (add z w) = add (add x z) (add y w)

-- Pointwise additive structures on all function spaces.
structure RawPA where
  homGroup : (X Y : SH) → G (Hom X Y)

-- The pointwise construction, kept visible in the field.
def paEval : RawPA where
  homGroup X Y := {
    zero := ⟨fun _ ↦ Y.zero, rfl,
      fun _ _ ↦ (Y.zero_add Y.zero).symm,
      fun _ ↦ Y.neg_zero.symm⟩
    add f g := ⟨fun x ↦ Y.add (f.toFun x) (g.toFun x), by
      rw [f.map_zero, g.map_zero, Y.add_zero], by
      intro x y
      rw [f.map_add, g.map_add]
      exact Y.interchange (f.toFun x) (f.toFun y) (g.toFun x) (g.toFun y), by
      intro x
      rw [f.map_neg, g.map_neg, Y.neg_add]⟩
    neg f := ⟨fun x ↦ Y.neg (f.toFun x), by
      rw [f.map_zero, Y.neg_zero], by
      intro x y
      rw [f.map_add, Y.neg_add], by
      intro x
      rw [f.map_neg]⟩
    zero_add f := Hom.ext' (fun x ↦ Y.zero_add (f.toFun x))
    add_zero f := Hom.ext' (fun x ↦ Y.add_zero (f.toFun x))
    add_assoc f g h := Hom.ext' (fun x ↦ Y.add_assoc (f.toFun x) (g.toFun x) (h.toFun x))
    add_comm f g := Hom.ext' (fun x ↦ Y.add_comm (f.toFun x) (g.toFun x))
    neg_add f g := Hom.ext' (fun x ↦ Y.neg_add (f.toFun x) (g.toFun x))
    add_neg f := Hom.ext' (fun x ↦ Y.add_neg (f.toFun x))
    neg_neg f := Hom.ext' (fun x ↦ Y.neg_neg (f.toFun x))
    interchange f g h i :=
      Hom.ext' (fun x ↦ Y.interchange (f.toFun x) (g.toFun x) (h.toFun x) (i.toFun x))
  }

-- The zero maps selected by a pointwise additive structure.
def zerosOf (p : RawPA) (X Y : SH) : Hom X Y := (p.homGroup X Y).zero

-- A zero-map family evaluates to the distinguished zero everywhere.
class PointwiseZero (z : (X Y : SH) → Hom X Y) : Prop where
  eval_zero : ∀ (X Y : SH) (x : X.Carrier), (z X Y).toFun x = Y.zero

instance : PointwiseZero (zerosOf paEval) where
  eval_zero _ _ _ := rfl

-- Precomposition preserves such a zero-map family.
class StableZero (z : (X Y : SH) → Hom X Y) : Prop where
  precompose : ∀ (W X Y : SH) (f : Hom W X), compose f (z X Y) = z W Y

instance (z : (X Y : SH) → Hom X Y) [PointwiseZero z] : StableZero z where
  precompose W X Y f := Hom.ext' fun x ↦
    (PointwiseZero.eval_zero X Y (f.toFun x)).trans (PointwiseZero.eval_zero W Y x).symm

-- An additive structure on all maps into Y, whose zero maps are stable under precomposition.
class PA (Y : SH) where
  homGroup : (X : SH) → G (Hom X Y)
  stable : ∀ (W X : SH) (f : Hom W X), compose f (homGroup X).zero = (homGroup W).zero

-- The pointwise structure on maps into Y, with the proved stability.
instance instPABuild {Y : SH} [StableZero (zerosOf paEval)] : PA Y where
  homGroup X := paEval.homGroup X Y
  stable W X := StableZero.precompose (z := zerosOf paEval) W X Y

-- The zero maps into Y, as used by diagrams.
class ZM (Y : SH) where
  zero : (X : SH) → Hom X Y
  precompose : ∀ (W X : SH) (f : Hom W X), compose f (zero X) = zero W

instance instZM {Y : SH} [p : PA Y] : ZM Y where
  zero X := (p.homGroup X).zero
  precompose := p.stable

-- A complex A → B → Y.
structure Complex (Y : SH) [ZM Y] where
  A : SH
  B : SH
  d : Hom A B
  e : Hom B Y
  zero_composite : compose d e = ZM.zero A

-- Precomposing the first arrow of a complex keeps the composite zero.
theorem Complex.precompose_zero {Y : SH} [ZM Y] (K : Complex Y) (W : SH) (f : Hom W K.A) :
    compose (compose f K.d) K.e = ZM.zero W := by
  calc
    compose (compose f K.d) K.e = compose f (compose K.d K.e) := rfl
    _ = compose f (ZM.zero K.A) := by rw [K.zero_composite]
    _ = ZM.zero W := ZM.precompose W K.A f

-- The coordinatewise product of pointed additive objects.
def product (X Y : SH) : SH where
  Carrier := X.Carrier × Y.Carrier
  zero := (X.zero, Y.zero)
  add a b := (X.add a.1 b.1, Y.add a.2 b.2)
  neg a := (X.neg a.1, Y.neg a.2)
  zero_add := by simp [X.zero_add, Y.zero_add]
  add_zero := by simp [X.add_zero, Y.add_zero]
  add_assoc := by simp [X.add_assoc, Y.add_assoc]
  add_comm := by simp [X.add_comm, Y.add_comm]
  neg_add := by simp [X.neg_add, Y.neg_add]
  add_neg := by simp [X.add_neg, Y.add_neg]
  neg_zero := by simp [X.neg_zero, Y.neg_zero]
  neg_neg := by simp [X.neg_neg, Y.neg_neg]
  interchange := by simp [X.interchange, Y.interchange]

theorem product_zero {A B : SH} : (A.zero, B.zero) = (product A B).zero := rfl

theorem product_add {A B : SH} (a b : A.Carrier × B.Carrier) :
    (product A B).add a b = (A.add a.1 b.1, B.add a.2 b.2) := rfl

theorem product_neg {A B : SH} (a : A.Carrier × B.Carrier) :
    (product A B).neg a = (A.neg a.1, B.neg a.2) := rfl

def identity (X : SH) : Hom X X := ⟨id, rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

def pair {X A B : SH} (f : Hom X A) (g : Hom X B) : Hom X (product A B) :=
  ⟨fun x ↦ (f.toFun x, g.toFun x), by rw [f.map_zero, g.map_zero, product_zero],
    fun x y ↦ by rw [f.map_add, g.map_add, product_add],
    fun x ↦ by rw [f.map_neg, g.map_neg, product_neg]⟩

-- A diagram X → M → Y with zero composite.
structure TwoStep (X M Y : SH) [ZM Y] where
  first : Hom X M
  second : Hom M Y
  zero_composite : compose first second = ZM.zero X

-- A choice of such a diagram A → M → Y for every complex A → B → Y.
structure DiagramFamily (Y : SH) [ZM Y] where
  middle : Complex Y → SH
  diagram : (K : Complex Y) → TwoStep K.A (middle K) Y

-- The map a ↦ (d a, 0) into B × Y, followed by the projection to Y.
abbrev forwardFamily (Y : SH) [ZM Y] : DiagramFamily Y where
  middle K := product K.B Y
  diagram K := {
    first := pair K.d (ZM.zero K.A)
    second := ⟨fun q ↦ q.2, rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
    zero_composite := rfl }

-- The graph b ↦ (b, e b) of the second arrow.
def Complex.graph {Y : SH} [ZM Y] (K : Complex Y) : Hom K.B (product K.B Y) :=
  pair (identity K.B) K.e

-- Composing d with the graph gives the first arrow of the forward diagram, because d ≫ e = 0.
theorem Complex.d_graph {Y : SH} [ZM Y] (K : Complex Y) :
    compose K.d K.graph = ((forwardFamily Y).diagram K).first :=
  Hom.ext' fun a ↦
    congrArg (Prod.mk (K.d.toFun a)) (congrFun (congrArg Hom.toFun K.zero_composite) a)

-- The second projection of the graph is e.
theorem Complex.graph_second {Y : SH} [ZM Y] (K : Complex Y) :
    compose K.graph ((forwardFamily Y).diagram K).second = K.e :=
  Hom.ext rfl

-- An object for every complex over Y, and a choice of element in each of them.
structure Objects (Y : SH) [ZM Y] where
  obj : Complex Y → SH

structure Section {Y : SH} [ZM Y] (T : Objects Y) where
  value : ∀ K : Complex Y, (T.obj K).Carrier

def zeroSection {Y : SH} [ZM Y] (T : Objects Y) : Section T :=
  ⟨fun K ↦ (T.obj K).zero⟩

-- Forgetting the arrows: the middle objects of a family of diagrams.
def DiagramFamily.objects {Y : SH} [ZM Y] (F : DiagramFamily Y) : Objects Y :=
  ⟨F.middle⟩

-- The middle objects B × Y of the standard diagrams.
-- ## Change this to def would fix the slowness
abbrev middleObjects (Y : SH) [ZM Y] : Objects Y :=
  (forwardFamily Y).objects

-- The product F 0 × ... × F (n-1) of a sequence of types.
abbrev FiniteProduct (F : Nat → Type 1) : Nat → Type 1
  | 0 => PUnit
  | n + 1 => FiniteProduct F n × F n

-- An element of the product, given by its components.
def FiniteProduct.mk {F : Nat → Type 1} (f : (i : Nat) → F i) : (n : Nat) → FiniteProduct F n
  | 0 => ⟨⟩
  | n + 1 => (mk f n, f n)

-- The product of the section spaces for the targets X i × Y j with i < m and j < n.
abbrev Sections (X Y : Nat → SH) [∀ i j, ZM (product (X i) (Y j))] (m n : Nat) : Type 1 :=
  FiniteProduct (fun i ↦ FiniteProduct (fun j ↦ Section (middleObjects (product (X i) (Y j)))) n) m

def zeroSections (X Y : Nat → SH) [∀ i j, ZM (product (X i) (Y j))] (m n : Nat) :
    Sections X Y m n :=
  .mk (fun _ ↦ .mk (fun _ ↦ zeroSection _) n) m

end ZeroDiagram

open ZeroDiagram

-- Evaluating the zero section for the target X 0 × Y 1.
example (X Y : Nat → SH) (K : Complex (product (X 0) (Y 1))) :
    (zeroSections X Y 1 2).2.2.value K = ((middleObjects (product (X 0) (Y 1))).obj K).zero := rfl

-- The zero sections for the first 30 * 30 targets.
-- ## Change the numbers 30 and 30 as you wish, the cost scales with their product
-- set_option trace.profiler true in
def gridSections (X Y : Nat → SH) : Type 1 := Sections X Y 30 30

set_option debug.skipKernelTC true in
def canonicalSections (X Y : Nat → SH) : gridSections X Y :=
  zeroSections X Y 30 30

-- #print axioms canonicalSections

open Lean Meta

def auxNames (e : Expr) : List Name :=
  (e.getUsedConstants.filter fun n => (n.toString.splitOn "_proof_").length > 1).toList

run_meta do
  let env ← getEnv
  let some (ConstantInfo.defnInfo d) := env.find? `canonicalSections | throwError "no decl"
  let out (t : String) : MetaM Unit := do
    let h ← IO.FS.Handle.mk ((← IO.getEnv "KQ_LOG").getD "/dev/null") .append; h.putStrLn t
  out s!"AUX value {auxNames d.value}"
  out s!"AUX type {auxNames d.type}"
  match env.find? `gridSections with
  | some (.defnInfo g) => out s!"AUX diagram {auxNames g.value} hint {match g.hints with | .abbrev => "abbrev" | .regular n => s!"regular {n}" | .opaque => "opaque"}"
  | _ => out "no diagram"
  let t0 ← IO.getNumHeartbeats
  let m0 ← IO.monoNanosNow
  let r := env.toKernelEnv.addDeclCore 0 100000 (Declaration.defnDecl { d with name := `Fresh.copy }) none
  let ok := match r with | .ok _ => "ok" | .error _ => "FAIL"
  let m1 ← IO.monoNanosNow
  let t1 ← IO.getNumHeartbeats
  out s!"HB {ok} {t1 - t0} ms {(m1 - m0) / 1000000}"
  if (← IO.getEnv "KQ_STEPS").isSome then
    let .ok ty := Lean.Kernel.check env {} d.value | throwError "check"
    match Lean.Kernel.isDefEq env {} ty d.type with
    | .ok b => out s!"RESULT {b}"
    | .error _ => out "RESULT error"
