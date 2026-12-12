# Direct laws from joint incidence constraints

[The entrypoint](NativePolarLawSolution.lean) works in the independent concise copy. Its [direct theorem](NativePolarLawSolution.lean#L44) derives the arithmetic and relational geometry from the [three joint recovery obligations](../work-native-intrinsic-recovery/NativeLocalDirect.lean#L16). Lean reports an empty axiom list for this implication, for the reverse comparison with the extended support equation, and for the individual deletion tests. The carrier, relation, marks and obligations remain explicit in the theorem.

## Three scoped alternatives to global axioms

[The extension](NativePolarMembership.lean#L15) keeps the old 17 addresses and appends three claims. Each new instruction uses only older addresses. The geometric implications proving the three rules work for arbitrary marked relations when those premises hold. None appeals to the existence of a model.

| Address | Problem addressed | What the solution proves | Premises |
| --- | --- | --- | --- |
| 17 | Choosing witnesses | Every finite prefix of requests has simultaneous witnesses for sums, their two symmetries and their diagonal pairings. The group and symmetries also work as relations on all points. | 1–6 and 14 |
| 18 | Extensionality | Agreement of all incidence observations on two radial points forces equality of the points, their entire row predicates and each tested proposition. | 1–5 |
| 19 | Identifying equivalent representatives | Each point has a unique pair of radial labels. Two such pairs are equal exactly when the points have equivalent incidence rows. | 1–6 and 14 |

[Finite witnesses](NativePolarNames.lean) are obtained by induction inside Prop. The result allows the chosen output to depend on the prefix length. [Relational operators](NativePolarRelational.lean) respect indistinguishability in both incidence arguments. [Row equivalence](NativePolarLawSolution.lean#L17) coincides with double negation of point equality. [Stability](NativePolarStability.lean#L50) of equality on arbitrary representatives is exactly the remaining condition for literal grid uniqueness. On the marked radial the geometry already gives an equality alternative.

The three claims solve specific problems inside this geometry. Global propositional extensionality ranges over arbitrary propositions. Quotient soundness concerns Lean's quotient constructor for arbitrary relations. Classical choice produces data from mere nonemptiness and its unrestricted type is generally data-valued. Adding those names to a list cannot discharge dependencies. The check is whether a replacement proof of the intended statement has an empty transitive axiom report.

[Membership](NativePolarMembership.lean#L103) means a true address has a supporting rule whose entire premise list is true, and conversely. Lean proves the following conditions equivalent.

* The original three conditional repairs hold.
* The 20-address interpretation satisfies the exact support equation.
* Any true address can be recovered by one checked instruction from other true addresses.
* Precisely addresses 0 through 19 hold.

The [original joint argument](../work-native-intrinsic-recovery/README.md) uses the fork, grid and rectangle-exclusion conditions together. The three new conclusions leave the selected class unchanged. [The stored-state implication](NativePolarLawSolution.lean#L78) derives the new claims from a realized old state. Its type still refers to older constructions. The three new addresses are logical consequences and have no new physical registers in that state.

## Where dependencies disappeared

The [comparison](boundary.json) checks identical printed Lean statements for two pairs of proofs. The sequence proofs of multiplication commutativity and the complete ArithmeticLaws proposition each use propext, Classical.choice and Quot.sound. [The drawing proofs](NativePolarDrawing.lean#L164) use none. They transport individual witnesses along an inner conjugation relation, use separation of limits, then combine a fixed sum and a reflected difference to [cancel the doubled unit](NativePolarDouble.lean). This gives addition, multiplication, subtraction, opposite, powers, conjugation and the Boolean truth tables. The direct package uses this proof. [Genuine two-sided inverses](../work-native-intrinsic-recovery/NativeLocalDirect.lean#L72) follow by projection and cancellation at nonzero radial points.

The [two roots of the opposite unit](NativePolarMarkPair.lean#L150) are exactly the admissible imaginary marks for the fixed ordered frame. This classifies the residual orientation choice. [Incidence from the pairing](NativePolarEdge.lean), [Hermitian exchange and conjugation of both normalized readings](NativePolarHermitian.lean), [compact spread zero exactly at incidence](NativePolarMetricDirect.lean), and [the hyperbolic denominator domain](NativePolarDomains.lean) have empty axiom reports. The hyperbolic domain here describes division by a nonzero denominator. There is no assertion that all such points lie inside the negative cone.

## What remains external

The complete point group as functions, agreement with the unmarked translation construction, full-plane anisotropy, totality of the compact denominator, separation by compact quadrance, and marked rigidity still depend on the three standard axioms. The point-group proof needs no external scalar model. The analytic arguments use raw Cauchy sequences of Gaussian rationals. [The marked comparison](NativePolarRelabel.lean#L130) proves uniqueness up to a unique mark-preserving relabeling between two existing solutions. These proofs bypass the completed scalar field and chosen chart. The [existence witness](NativePolarLawSolution.lean#L83) still uses the prior model construction. An axiom-free existence proof and an axiom-free derivation of all earlier foundational claims remain open. Lean's type theory and definitions of the geometric tests still supply the formal language.

## Verification

[The theorem inventory](theorems.json) includes all 268 explicit theorem declarations in these 35 mathematical modules, including 52 private theorems. Of these, 183 have no axiom dependencies, 84 use the three standard axioms, and one uses only Quot.sound. [The ownership inventory](core-owners.json) also counts generated declarations, for 471 declarations including 342 theorem constants. The collector rejects owned axioms, unexpected dependencies including sorryAx, and Mathlib or Drk imports. Its 51 proof traces distinguish transitive proof dependencies from imported modules. Of these, 33 also exclude Gaussian rational and Cauchy machinery and all Lean axioms. On 22 selected proofs the collector additionally excludes the listed native arithmetic and comparison operations. Inductive syntax and recursion on naturals remain available.

Run these in this folder with the pinned toolchain installed. The last command compiles all 35 modules into an empty temporary search directory, checks dependency resolution, reruns the collector and compares the inventory. Earlier modules are hash-checked cached prerequisites.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B checkpoint.py --dry-run
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```
