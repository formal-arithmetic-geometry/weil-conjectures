# Exact G pair

Evidence: direct Tensor-root raw Expr capture at call 69 and pinned source definitions of `CategoryTheory.Quotient.lift₂` and `Functor.bifunctorMapHomotopyCategory`. Subscript `i` means L or R; each alias denotes the corresponding **raw Expr**, not a newly elaborated term. The lossless serialized operands and inferred types are `exact/pair-69.txt.zst` and `exact/pair-447511.txt.zst` in the checksummed archive.

Put `S_i = Sheaf schemeX.smallEtaleTopology A`, `c_i = ComplexShape.up Int`, `C_i = HomologicalComplex S_i c_i`, `r_i = HomotopyCategory.homotopic S_i c_i`, `K_i = HomotopyCategory S_i c_i = CategoryTheory.Quotient r_i`, and `q_i = HomotopyCategory.quotient S_i c_i : C_i ⥤ K_i`. The category/instance Exprs are side indexed: their printed heads agree but some raw terms differ. `J_i` is defined in `J-pair-exact.md`; `F_i := ((postcompose₂.obj q_i).obj J_i) : C_i ⥤ C_i ⥤ K_i`.

For each side the exact captured source functor is an eight-argument `@Functor.mk`:

```lean
G_i := @Functor.mk C_i catC_i (K_i ⥤ K_i) catFunctorKK_i O_i M_i I_i P_i
  : C_i ⥤ K_i ⥤ K_i
```

Here `catC_i`, `catFunctorKK_i`, `O_i`, `M_i`, `I_i`, `P_i` are respectively raw argument indices 1, 3, 4, 5, 6, 7 of the `Functor.mk` subexpression at call 69; indices 0 and 2 are the printed category aliases. Their exact raw hashes L/R are 512758364/2311594377, 1935896060/1927438000, 1223828265/4136840972, 363735625/2378775893, 3378276751/3272754448, and 3215321936/2082494815. This index-and-capture definition is lossless even for compiler-generated proof terms.

The instantiated field types are `O_i : C_i → (K_i ⥤ K_i)`, `M_i : {X Y : C_i} → (X ⟶ Y) → (O_i X ⟶ O_i Y)`, `I_i : ∀ X, M_i (𝟙 X) = 𝟙 (O_i X)`, and `P_i : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), M_i (f ≫ g) = M_i f ≫ M_i g`. The source construction identifies `O_i X = Quotient.lift r_i (F_i.obj X) (by aesop)` and `M_i f = Quotient.natTransLift r_i (F_i.map f)`; the two proof fields are the generated `lift₂._proof_4` and `lift₂._proof_6`. The `lift₂._proof_2` compatibility proof inside the object action is charged separately at call 70 and at call 447512.

The exact G pair has raw hashes 2279608158/3385509635. At calls 69 and 447511 the same G pair is applied to `KX.as` and `KY.as` respectively, each an object of C obtained from a K object. At both h endpoints, its map action is applied to distinct C morphisms `a` and `b`.

**Identity verdict:** exact raw Expr identity with the intermediate `Functor.mk` passed to the first `Quotient.lift` inside `Quotient.lift₂`; source and raw subexpression evidence agree. `G` is neither the raw `curriedTensor` expression nor a literal `Functor.uncurry` application. It contains J as an exact raw subexpression on each side, verified by the new observer; the source path is `G.obj → F.obj → postcompose₂.obj q → J`. G and J do not have the same type.
