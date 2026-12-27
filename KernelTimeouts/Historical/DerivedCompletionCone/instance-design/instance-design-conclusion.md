# Can better instances prevent the DCC blow-up?

Two questions about `HistoricalR2.realInlineCone` (DCC), Lean 4.33.1:

1. Does it help to find `Preadditive (Sheaf J D)` directly, before `Abelian`, so that the group of morphisms does not contain the `HasSheafify` proof?
2. Is there a way around the `IsGrothendieckAbelian` proof?

The numbers are kernel steps for the final comparison of the inferred type with the declared type.
This is the counter that `maxHeartbeats` limits.

## Short answers

1. **No. A direct `Preadditive` instance changes nothing.** The derived category needs `Abelian`, so its definitions still take `Preadditive` from there. Even removing the `HasSheafify` difference completely saves only 0.03%, because the `IsGrothendieckAbelian` difference is still there.
2. **Yes, and the same method works for both proofs.** Add instances for `ModuleCat R` that do not have a proof as an argument. DCC then takes **74,654** steps instead of 718,647,938.
3. **It works as a real source change.** We added three instances to the Weil sources. The original DCC then compiles with unmodified Lean and default limits, in under 5 s including imports.

4. **We do not recommend it as a general fix.** These are shortcut instances. They work only if the new form is used everywhere. When the old and the new form meet, the full cost is back: 718,647,897 steps (section 4).

## 1. `Preadditive` before `Abelian`

| Version | Steps |
| --- | ---: |
| original | 718,647,938 |
| `Preadditive (Sheaf J D)` as an instance with higher priority | the elaborated type and value are the same as before |
| the same, and `Abelian (Sheaf J D)` built on top of it | 718,647,941 |
| `HasSheafify` proof (`P1`) written the same way on both sides, everywhere | 718,426,578 |
| `IsGrothendieckAbelian` proof (`P3`) written the same way on both sides, everywhere | 718,642,274 |
| both | 74,654 |

**Why it does not help.**

- `DerivedCategory C` takes `[Abelian C]`. The definitions below it (complexes, homotopy category, total complex) are stated for a general `C` and use `Abelian.toPreadditive`. For `C = Sheaf J D` this becomes `Abelian.toPreadditive (sheafIsAbelian … P1)`. Instance search is not asked again, so the priority of another instance has no effect.
- Building `Abelian` from the new `Preadditive` keeps `P1` as an argument of the `Abelian` instance.
- The instance is not the expensive part. Comparing the two `Preadditive` instances alone costs 37 steps. The kernel opens both groups because their source and target differ, and these contain `P1` and `P3` through the tensor product. The row with `P1` written the same way everywhere is the most that any change to `P1` alone can give.

## 2. Instances without proof arguments

**The rule in Lean.** When a definition is added, `abstractNestedProofs` replaces proofs inside its value by lemmas `_proof_n`, but not in its declared type. There are two cases where nothing is replaced:

- there is no proof in the term, or
- the proof is a constant applied only to variables, such as `inst J R`.

`P1` and `P3` are in neither case. For `P3` the reason is small: the Mathlib instance is stated for `[Ring R]`, so in our term it is applied to `CommRing.toRing`, which is not a variable.

This gives two workarounds.

**A. Proof instances applied to variables only**

```lean
instance (R : Type (u + 1)) [CommRing R] : IsGrothendieckAbelian.{u + 1} (ModuleCat.{u + 1} R) := inferInstance

instance [EssentiallySmall.{u + 1} C] (J : GrothendieckTopology C) (R : Type (u + 1)) [CommRing R] :
    HasSheafify J (ModuleCat.{u + 1} R) := inferInstance
```

**B. Data instances with the proofs inside**

```lean
noncomputable instance [EssentiallySmall.{u + 1} C]
    (J : GrothendieckTopology C) (R : Type (u + 1)) [CommRing R] :
    Abelian (Sheaf J (ModuleCat.{u + 1} R)) := sheafIsAbelian

noncomputable instance [EssentiallySmall.{u + 1} C]
    (J : GrothendieckTopology C) (R : Type (u + 1)) [CommRing R] :
    MonoidalCategory (Sheaf J (ModuleCat.{u + 1} R)) := monoidalCategory_sheaf_of_essentiallySmall _ _
```

and the same for `BraidedCategory`. The first one hides `P1`, the second one `P3`. The new instances agree with the old ones by `rfl` at instance transparency. For this they must not carry `@[implicit_reducible]`: with that attribute they agree only one level higher.

| Site and ring | No change | A | B |
| --- | ---: | ---: | ---: |
| `J` and `R` variables | 718,647,938 | **74,654** | **74,654** |
| small étale site of a scheme `X`, `R` variable; instances for `J` and `R` | 718,647,951 | 718,642,304 | 718,647,950 |
| the same; instances for `X` and `R` | | **74,654** | **74,654** |
| the same, and the ring is `ULift (ZMod n)` | | 718,647,977 | **74,708** |

A for `P3` together with B for `P1` also gives 74,654.
The new `Preadditive` and `Abelian` instances of section 1 together with A for `P3` give 718,642,277, because `P1` is still an argument of the `Abelian` instance.


- **A is the smaller change, but it is fragile.** As soon as the site or the ring is not a variable, Lean abstracts the proof again.
- **B is robust in the ring.** For the site, the instance must not take a proof either. `EssentiallySmall X.Etale` is such a proof, so the small étale site needs its own instance with the arguments `X` and `R`. The same holds for the pro-étale site, which we did not run.

## 3. As a real source change

We added the three instances of B, for a general site, to `GrothendieckAbelian/Monoidal/Defs.lean` ([diff](specialised-instances.diff)) and rebuilt up to `DerivedCategory.Complete.Defs`.

- The build succeeded and no other file needed a change.
- The original DCC, unchanged, compiles with unmodified Lean and default limits in under 5 s, imports included. Without the instances the same file fails after 173 s with `(kernel) deterministic timeout`.
- The final comparison takes 74,654 steps.

## 4. Why it works, and when it does not

**Why it works.** The fix does not make any comparison cheaper. It removes the reason for the comparison.

- Before: the value contains `sheafIsAbelian … (realInlineCone._proof_1 …)`, and the declared type contains `sheafIsAbelian … (hasSheafify_of_essentiallySmall …)`. The two terms differ, so the kernel unfolds them, down to 896 comparisons of groups.
- After: both contain `abelian_sheaf_moduleCat J R`. There is no proof in this term, so Lean has nothing to replace in the value. The two terms are identical, and the kernel accepts them without unfolding.

The proof is still there, inside the body of the shortcut. As long as the kernel never unfolds the shortcut, it does not see it.

**When it does not work.** We compared `tensorLeft K` elaborated without the new instances with `tensorLeft K` elaborated with them:

| Comparison | Steps | Sheaf-level `homGroup` comparisons |
| --- | ---: | ---: |
| old form with A | 718,647,880 | 896 |
| old form with B | 718,647,897 | 896 |

This is the full cost of DCC. The kernel has to unfold the shortcut, finds the proof written in another way, and continues as before.

The old form is hard to avoid. A lemma stated for a general coefficient category `A`, applied to `A = ModuleCat R`, gives the old form, while a statement written directly for `ModuleCat R` gives the new one. So the shortcuts repair DCC, but they create a new pair of forms that can meet elsewhere. This also holds for A, which carries no data: what matters is that one proof has two forms.

## Limits

- Only the modules up to `DerivedCategory.Complete.Defs` were rebuilt, at the commit of the DCC reproduction. The rest of the project was not tested with these instances.
- **This does not repair SlowDerivedTensor.** With the same three instances its comparison did not finish in 60 s, and we stopped it. We did not look for the reason.
- The four proofs of the double complex are still compared as before when two different forms do meet. The instances prevent the difference; they do not make the comparison cheaper.
- The last three rows of the first table rewrite the finished term. The other versions were elaborated by Lean.

## Files

- [instance-design.tsv](instance-design.tsv): all runs.
- [specialised-instances.diff](specialised-instances.diff): the source change of section 3.
- [repro](repro): one Lean file for each run (`mixed_A.lean` and `mixed_B.lean` for section 4), and the original DCC for section 3 (`DccOriginal.lean`). The step counts use the kernel observer of [homgroup-provenance](../homgroup-provenance/repro). `preAbelian.lean` is "`Abelian` built on top", `A`/`B` are the two workarounds, `etale` is the small étale site.
