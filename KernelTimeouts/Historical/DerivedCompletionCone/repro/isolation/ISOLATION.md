# Why does a zero section trigger comparisons of algebra laws?

This is the summary of the layer isolation. Details: [TRACE.md](TRACE.md) (live route, proof origin, caches), [CONTROLS.md](CONTROLS.md) (variants and costs), [alignment](alignment/) (tests on fixed operands). Two pairs were studied: the published Graph pair, and the Forward pair with one diagram family and `DiagramFamily.objects`. Stock Lean 4.33.1, `import Init`, one thread, default options; no `sorry`; axioms at most `propext` and `Quot.sound`. Stock HB and observer HB are never combined. The results show that this mechanism occurs in this example and make no claim about other declarations.

## The five answers

**1. Which proof representation first differs, and where does it survive?**
Before nested proofs are abstracted, the declared type and the value contain the same instance family `fun i => instZM (Y i) (instPABuild (Y i) p)`. Abstraction replaces `p : StableZero (zerosOf paEval)` in the value by one new constant, `canonicalSections._proof_1`. This is one occurrence, created once and not reused from elsewhere. Restoring its body makes the two types identical, and the conversion costs 8 HB (Graph) or 7 (Forward).
At the costly pair the group structure on both sides is `paEval`, and the target `Y 0` is identical. The difference survives only inside the source object, in the implicit instance argument of `Complex.A Y inst K`.

**2. Which decision makes a request for middle objects reach a whole family?**
Two decisions. `middleObjects` as an `abbrev` is unfolded on both sides, whereas as a `def` its arguments are compared and found equal. Below it, the family is an argument of a regular definition, `present` or `DiagramFamily.objects`, so the two whole families are compared before the middle object is selected. Taking `middle` directly, or selecting between already projected functions, avoids this. A variable order and a regular `present` are both unnecessary.

**3. What first requests the zero map?**
The first arrow. The request is the zero argument of `pair` in `TwoStep.first`: in the reverse family for Graph, which is visited first, and in the only family for Forward. The certificate is not needed: removing `zero_composite` leaves the cost. It is a second possible route, though. If the arrow's zero is hidden behind a regular helper and the certificate is `Eq.refl (ZM.zero K.A)`, the costly comparison comes back under the certificate.

**4. What does one algebra comparison cost?**
In observer HB, 12,104 for the pair. The eight laws account for 89.6% of the constructor comparison, and the zero, addition and negation with their type for 10.3%. The largest law, `interchange`, takes 2,767. Within it, two comparisons of `map_add` statements take 42%. Proof bodies are not compared; the cost is in comparing the propositions they prove.

**5. What changes at later requests, and why does the regular control avoid the work?**
At the first request the kernel reaches the projection `PA.homGroup inst`, does not find it in its weak-head cache, and compares the two group structures. While doing so it stores the reduced projection for both forms of the instance. A later request with the same instance terms finds both entries, reduces at once to the two zero maps, and never asks for the groups. What is reused is a reduction, not a proved equality. The regular control never reaches any of this, because it stops at the arguments of `middleObjects`.

## Tests on fixed operands (stock HB, one target)

Each row compares two terms in a fresh checker, after checking that both are well typed with equal types. `L` and `R` are the instances with the abstracted and the original proof.

| Pair | Graph | Forward |
| --- | ---: | ---: |
| The two instances | 24 | 24 |
| The two source objects `K.A` | 21 | 21 |
| Zero maps, original | 26,420 | 26,415 |
| Zero maps, rebuilt without sharing (sham) | 28,684 | 28,679 |
| Zero maps, receiver aligned | 25,289 | 25,284 |
| Zero maps, **source aligned** | **187** | **187** |
| Zero maps, both aligned | 2 | 2 |
| Group structures, original (receiver and target already equal) | 25,108 | 25,103 |
| Group structures, source aligned | 2 | 2 |

So the difference in the source object is enough to sustain the whole cost, although the two source objects are themselves compared in 21 HB. Aligning the receiver saves about 4%. The sham rebuild costs 9% more because pointer sharing is lost; this is the size of the noise in such edits.

| `middleObjects` replaced by an alias, same arguments | Graph | Forward |
| --- | ---: | ---: |
| `abbrev` / `abbrev` | 31,404 | 28,730 |
| regular / regular | 34 | 34 |
| `abbrev` / regular | 31,406 | 28,732 |
| regular / `abbrev` | 31,406 | 28,732 |

The kernel hint of this one head decides the outcome. Both sides must be regular.

## What removes the costly comparison

Graph pair, `abbrev`, stock HB. The `def` control is 786 at 1 target and 5,811 at 16 unless noted.

| Change | 1 target | 16 targets | Costly pairs at 16 |
| --- | ---: | ---: | ---: |
| None | 32,212 | 506,065 | 16 |
| `Sections` regular (`def` control 84) | 84 | 84 | 0 |
| Fixed order | 32,208 | 506,031 | 16 |
| `present` as `abbrev` | 32,395 | 508,448 | 16 |
| `middle` of one family directly | 1,035 | 9,722 | 0 |
| Select between projected functions | 1,384 | 14,875 | 0 |
| No certificate | 31,750 | 498,718 | 16 |
| Arrow zero behind a regular helper | 5,254 | 75,648 | 0 |
| The same, certificate `Eq.refl (ZM.zero K.A)` | 33,750 | 530,571 | 16, under the certificate |
| `pair` as `abbrev` | 8,739 | 131,301 | 0 |
| Algebra behind a regular `pointwise` | 5,579 | 80,593 | 0; the groups close at their arguments |
| Four laws in `G`, maps unchanged | 23,074 | 359,938 | 16, cheaper |

## Why the cost repeats

**Prediction tested:** one costly comparison per distinct instance term that the kernel meets. Four components, Graph pair, stock HB:

| Targets | Written out as a product | As a function of the index |
| --- | ---: | ---: |
| A, B, A, B | 60,265, **2 pairs** | 150,237, 4 pairs |
| A, A, B, B | 60,265, **2 pairs** | 140,947, 4 pairs |
| A, A, A, A | 30,264, 1 pair | 49,204, 1 pair |
| four different | 120,262, 4 pairs | 126,994, 4 pairs |

Written out, repeated targets give the same instance term, and the count is the number of different targets. As a function such as `fun i => Y (if i % 2 == 0 then 0 else 1)`, the instance keeps the unevaluated index. The four terms are then all different, although only two targets occur. The same happened for `Y (i / 4)` at 16 components: a count of 4 was predicted for reduced terms, and 16 pairs were found. **The cost follows the instance expression, not the value of the target or its position.**

**Cache.** A log of the kernel's reduction cache shows the entries for `PA.homGroup inst` being stored during the first request and found at the later one. In a diagnostic kernel that ignores only those two hits, the later request rises from 164 to 12,153 observer HB. If they are stored beforehand, the first group comparison disappears.

**Slopes** (stock HB per additional target, 16 to 321):

| Layout | Slope | Observer HB per target: algebra / diagram / zero requests / outer |
| --- | ---: | --- |
| Graph, distinct | 31,254.6 | 12,085 / 1,421 / 251 / 282 |
| Forward, distinct | 28,559.6 | 12,085 / 704 / 120 / 202 |
| Graph, shared target | 5,315.1 | 0 / 1,449 / 296 / 270 |

The remaining cost with a shared target is mostly the comparison of the diagrams themselves (72%). Time per stock HB rises with size, from about 80 to 103 ns between 16 and 321 targets for Graph.

## Status of the claims

| Claim | Status |
| --- | --- |
| The route from the final conversion to the costly group pair | Observed in the declaration |
| One new proof constant is the only initial difference | Supported by a checked intervention |
| The source object carries the difference at the costly pair and is enough to sustain the cost | Supported by a checked intervention on fixed operands |
| The hint of `middleObjects` decides whether the families are compared | Supported by a checked intervention, on fixed operands and on the source |
| The first arrow owns the request; the certificate can own it when the arrow does not | Observed, and supported by source variants |
| Later requests reuse the reduction of `PA.homGroup inst` | Supported by an intervention in a diagnostic kernel |
| One costly pair per distinct instance term | Inferred from eight layouts, all consistent |

**Not done:** replaying a captured later request in a fresh checker; logging the kernel's branch name at `middleObjects` (the fixed-operand test shows its effect); varying only the preservation proofs of the maps while keeping the operations and laws fixed.
