# From one moving pair to every comparison

[The main theorem](ExtendSelection.lean#L44) works with an arbitrary comparison function F on a type X and marks e, f, o. Write K(x,y,z) for F(x,y) = z and P for Links K. Under [local return](../work-intrinsic-reflection/ReflectCell.lean#L85), P(x,y) is equivalent to F(x,y) = o. Here an axial point is a point on the axis through e, given by the incidence predicate Radial P e. No list of geometries or exhaustiveness theorem is used.

The main step is the following change of quantifiers. Allow a starting pair (e,t). For a readout U and an offset c, write **A(U,c,x,y)** for [PairAt](ExtendInput.lean#L43). This means that x and y survive separately as images of e and t at that offset. Write **Z(x,y)** for “x and y are axial and F(x,y) = o.”

| What is fixed | What varies | What is recovered |
| --- | --- | --- |
| Offset o | All readouts, either order | Exactly Z. This is the [first condition](ExtendInput.lean#L47). |
| One readout U | Any offset | At least one surviving pair. This is the [second condition](ExtendInput.lean#L54). |
| Any readout U | Axial offsets, in order | Every ordered pair of Z exactly once, missing one offset. This is [proved](ExtendRebuild.lean#L86). |
| Any readout U | All inputs, including points outside the axis | A single offset and a single pair of motions suffice to reproduce every comparison at every finite stage. This too is proved. |

More precisely, the [joint hypothesis](ExtendInput.lean#L57) asks for local return and the existence of one t satisfying both equations below. The ranges of U in these equations are the generated readouts.

    Z(x,y) ↔ ∃ U, A(U,o,x,y) ∨ A(U,o,y,x)
    ∀ U, ∃ c x y, A(U,c,x,y)

The test leaves t unrestricted. [The first equation forces](ExtendFrame.lean#L45) t to be the unique axial partner with F(e,t)=o. It also recovers exactly [the previous two-row condition](ExtendRelation.lean#L60) without assuming the second equation. The proof keeps a right-hand image fixed. Any two nonzero left-hand images must lie on the same polar column and hence coincide. The [distance estimate](../work-intrinsic-orbits/OrbitApart.lean#L57) excludes a second meeting at the origin. [This proves separation](ExtendInput.lean#L83). The two-row condition already supplies the [classification of graph symmetries](../work-intrinsic-orbits/OrbitSelection.lean#L43) and [fixed-scalar arithmetic](../work-intrinsic-symmetries/SymIntrinsic.lean#L55).

## What survives

A [paired motion](../work-native-total-comparison/NativeTotalPairs.lean) consists of two relations M and N. Each covers the points in both directions and respects alignment on every line through the origin. Whenever M sends x to a and N sends y to b, F(x,y)=F(a,b) and F(y,x)=F(b,a). These motions leave labels fixed. A graph symmetry can also move the label.

A [readout](../work-intrinsic-rank/RankInput.lean#L43) uses a reversed comparison returning o, printed expressions, a speed bound and a process emitting points and their conjugates. At cutoff k, a [passing pair of motions](../work-intrinsic-motion/MotionChart.lean#L43) must take e on the left to c+z for some z fitting every sample through k. Each fit uses two incidence balls with squared radius 1/(j+1) at mark j. The sum here is defined projectively. For A, a passing pair taking e to x must exist at every cutoff, and a passing pair taking t to y must exist at every cutoff. The witnesses can vary with the cutoff and can be different on the two sides.

[Each finite recomputation](ExtendFinite.lean#L48) gives the entire original table. In the [persistent recomputation](ExtendRedo.lean#L45), combine an independently surviving left image and right image at a common offset and read their original label. Under local return alone, exact recovery of all possible labels at just [one incident cell](ExtendMix.lean#L100) is equivalent to recovering the entire table for that readout. Testing just the zeros of the unit row is also equivalent.

Once the first equation holds, no extra output can occur. The remaining question is whether even one output survives away from the origin. [One such cell](ExtendFinite.lean#L85) supplies a **common** pair M,N and an offset o or e passing every cutoff, with

    F(x,y) = z ↔ ∃ a b, M(x,a) ∧ N(y,b) ∧ F(a,b) = z.

The second equation gives that cell for every readout. [It is equivalent](ExtendRebuild.lean#L74) to interchanging finite recomputation and independent survival without changing any comparison.

## What this says about the null response

For any readout that meets z, the [offset law](ExtendAction.lean#L56) is exact.

    A(U,c,x,y) ↔ c+z=x ∧ y is axial ∧ F(x,y)=o.

The [two coordinates determine one another and the offset](ExtendAction.lean#L81). The [missing offset](ExtendOffsets.lean#L84) is the additive opposite of z. At that offset the left image would have to be the origin, which cannot be a motion of e.

With local return and the first equation, the following conditions on an individual readout are equivalent.

* A pair survives at some offset.
* There is an output pair occurring at [exactly one of o and e](ExtendContrast.lean#L84).
* Every two different axial offsets are [distinguished by some output pair](ExtendContrast.lean#L44).
* The persistent recomputation [recovers the whole table](ExtendRebuild.lean#L62).

If the two responses at o and e agree pointwise, [no point meets the readout](ExtendContrast.lean#L67). Negating that agreement gives **double-negated** existence. A witnessed difference gives existence. The argument does not silently pass from one to the other.

[Two explicit models](ExtendWitness.lean#L55) separate these issues from local return. The twisted extension has asymmetric entries and no readouts. Its second equation is vacuous for every t while the first fails for every t. The untwisted extension already has whole comparison, centre roots and separation at the origin. No persistent recomputation introduces a false entry. For one particular readout every finite recomputation is exact, yet every persistent entry would have to have **both inputs at the origin**. Both equations fail in this model. Whether the first equation implies the second remains open.

## Logical strength and scope

[One explicit Boolean sequence](ExtendBounds.lean#L94) suffices for the bound question for each square value under the two-row condition. The proof uses the existing printed stream for a point or its incident partner. At precision n it [examines sample 32(n+1)−1](ExtendCut.lean#L46). The finer radius leaves room for the displacements in the incidence-ball estimates. [The tests](ExtendDecide.lean) are obtained from integer comparisons on the printed codes. There is no binary countable choice premise.

[Under the full test](ExtendEntry.lean#L44), WLPO holds. In words, for every Boolean sequence, either it is all false or it cannot be all false. The following four stronger statements are equivalent under that test.

1. Every square value has a witnessed positive rational bound.
2. Any two distinct radial points have a positive rational squared radius at which their balls have no radial point in common.
3. Boolean Markov's principle holds. If it is impossible for a sequence to lack a true term, it has a true term.
4. LPO holds. Every Boolean sequence is all false or has a true term.

None of the four stronger statements is assumed in selection. The equivalences do not establish any of them unconditionally.

[Recovery](ExtendRelation.lean#L84) proves equivalence with the preceding motion test. The main result includes the intrinsic chart with arithmetic, quadrance and spread, point logic, the closed compact comparison on flags, the two opposite phase labels, and a canonical matching of the fixed scalars of any two passing tables. [Iteration](ExtendEntry.lean#L57) preserves the criterion and records its return. [Existence](ExtendEntry.lean#L74) remains equivalent to existence of a closed whole function table.

Local return still requires a probe frame, orbit separation, a path equation and a calibrated joint observation. The two reproduction requirements have not been derived from bare invariance. An unconditional full witness and identification with the analytic CH²/CP² dual pair remain open.

## Audit

The [formula inventory](Inputs.md) traces 120 declarations, including 14 from core logic and 11 project constructors and recursors. These are dependencies of the statement. Four local definitions enter it, namely PairAt, Copies, Extends and Test. The other three are the persistent comparison Redo, the finite comparison PrefixRedo and the refinement index refined. The [standalone formula](proofs/Datum.lean) imports only Init.

The [theorem inventory](theorems.json) contains 74 theorems across 18 local mathematical modules. The [audit](extend-audit.json) covers all 84 declarations, including seven definitions and three generated matchers. [ExtendReplay](ExtendReplay.lean) rechecks each of the following sets in its own empty Lean 4.29.1 kernel environment at trust level zero.

| Proof | Submitted declarations | Theorems | Generated recursors |
| --- | ---: | ---: | ---: |
| Direct selection | 11,774 | 8,620 | 235 |
| Criterion recovery | 3,334 | 2,488 | 59 |
| Counterexamples | 12,269 | 8,906 | 242 |
| Combined | 12,857 | 9,398 | 244 |

Ordinary compilation transitively loads [37 historical family-search modules](forbidden.txt). No declaration from them occurs in any of these four sets. The direct and recovery proofs also exclude the explicit field models. No Mathlib or Drk module is loaded. The [historical controls](probes/Scope.log) include four earlier results using propext, Classical.choice and Quot.sound. All local theorems have empty axiom lists.

For each of the 9,398 theorems, including the recording rules, the combined audit adds two kernel proofs of membership. One is in the fixed incomplete table. The other is conditional on a whole realization. These proofs preserve all the premises of the original statements. They do not discharge the joint test or justify Lean's type theory from within the table.

The [standalone checker](proofs/Check.lean) compares all 106 project declarations used by the test against the formula above. The checker uses the Lean API. Its proof payloads have no imports, axioms or quotient primitives. The [direct replay](proofs/Direct.log) checks 12,009 declarations. The [combined replay](proofs/Extend.log) checks 31,897 declarations including 28,194 proofs after recording.

From this directory, run any of the following.

```sh
python3 -B proofs/recheck.py
python3 -B check_entrypoint.py
python3 -B probes/query.py ExtensionTest.select_extension --to ExtensionTest.pair_single
python3 -B probes/query.py ExtensionTest.exchange_iff --to ExtensionTest.redo_rigid
python3 -B probes/query.py ExtensionTest.logical_strength --to ExtensionTest.decidable_thresholds
python3 -B probes/query.py ExtensionTest.recorded_boundary --to ExtensionTest.null_test
```

The first command needs only the proofs directory and pinned compiler. Set `EXTEND_LEAN_ROOT` for a different installation path. The second also checks the [preceding orbit checkpoint](../work-intrinsic-orbits/README.md), both fresh build receipts, the source and compiler pins, and the statement and proof inventories. Add `--rebuild` to rerun the standalone checks and compile all local modules in another fresh directory.
