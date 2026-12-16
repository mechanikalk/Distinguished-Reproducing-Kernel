# From an orbit to the two adjoint signs

This is a continuation of [the two-step test](README.md). The new work consists of 28 theorems in seven OrbitRise modules, with no new source definitions or postulates. All implications and equivalences carry their hypotheses explicitly. The first five modules work on a relation, with no scalar field supplied. The last two test homogeneous field models. The model results distinguish algebraic complexification from identification of the complete complex numbers.

## What the signs mean

In [OrbitRiseDual](OrbitRiseDual.lean), write \(B_v\) for the hyperbolic boost generator and \(C_v\) for the compact generator. Both act on the same homogeneous triples. The two pairings in [CycleForms](../work-intrinsic-product-cycle/CycleForms.lean) give these adjoints.

| Operator | Positive form hh | Signed form hhMinus |
| --- | --- | --- |
| Hyperbolic \(B_v\) | \(B_v\) | \(-B_v\) |
| Compact \(C_v\) | \(-C_v\) | \(C_v\) |

Each is skew for the form it generates isometries of. With a common positive pairing, the hyperbolic generator is self-adjoint and the compact generator is skew-adjoint. These signs also occur over the real example. The extra question is how to change directions consistently **between** the two.

### Two joint tests

Take an arbitrary map \(d\) on the direction plane. Write \(p=(1,0)\), \(E=(1,0,0)\), \(P=(0,p)\), and \(C=C_{d(p)}\). Let \(\pi_s\) read the two spatial coordinates and \(\pi_0\) the first coordinate.

1. For every \(v\), require \(\pi_s(C_{d(v)} B_p P)=\pi_s(B_v C P)\).
2. Require \(\pi_0(C^4 E)=1\).

The first test forces \(d(v)=c v\) with \(c^*=-c\). It permits zero. The second test reads \((c^2)^2=1\). If \(c^2=1\), then \(cc^*+1=0\), contradicting anisotropy. Hence \(c^2=-1\). This is an exact return of a coordinate, so an arbitrary projective rescaling would change the test.

[dual_iff](OrbitRiseDual.lean) proves that the two tests together are equivalent to the full mixed-product law plus preservation of the entire compact cubic table. [dual_operators](OrbitRiseDual.lean) gives a common skew operator \(J\) with \(J^2=-I\), \(C_{d(v)}=JB_v\), commutation with each \(B_v\), and agreement of every ordered four-factor product. The fourth power of a compact **generator** on all homogeneous triples need not be the identity. It is the return on the selected axis that is used.

## The intrinsic calculation

* [OrbitRiseRatio](OrbitRiseRatio.lean) and [OrbitRiseThermal](OrbitRiseThermal.lean) give a constructive source of motions. Take a recovered pair \(x\ne x^*\). For a fixed diagonal label \(t\), the equation \(c(t+x^*)=t+x\) determines a nonidentity unit. Distinct shifts give distinct units by cancellation. On any nonradial input these units give distinct incidence rows. At arbitrarily late stages a newly emitted diagonal label below a chosen resolution yields a motion outside any given finite list of rows. The vanishing and visibility conclusions concern the emitted label. They do not assert that an instrument observes the motion.
* [OrbitRiseRows](OrbitRiseRows.lean) proves the sharp finite test. The second mark and its incident opposite are attainable. A third distinct row, even under simultaneous table symmetry, is equivalent to escaping every finite list under motions that preserve comparison values. In its absence the two rows exhaust the orbit. The proof of escape uses finite induction on forbidden rows and does not choose an infinite sequence of representatives.
* [OrbitRiseSkew](OrbitRiseSkew.lean) works with the family \(T_i\) given by exchanging the two recovered coordinates and scaling by \(i\). \(T_e\) is self-adjoint. Unbounded growth is equivalent to also having a nonzero skew member of this family. It has square \(-dI\) on rows, where \(d\) is the norm of \(i\). A fixed square root of this **one** norm is equivalent to existence of an orthogonal output pair. An arbitrary skew operator outside this family is insufficient.
* [OrbitRiseCycle](OrbitRiseCycle.lean) shows that skewness plus just one four-step path from the unit to itself normalizes that very exchange. Every comparison is preserved, two applications give the additive opposite and four recover exactly the original incidence row. The earlier two-step growth criterion is equivalent to ordinary orbit growth together with fixed roots for **all** represented norms. The single path alone does not give that stronger result.
* [OrbitRiseModels](OrbitRiseModels.lean) connects the two calculations. Escaping every finite list is equivalent to the spatial mixed test with \(d(p)\ne 0\). ComplexOverFixed is equivalent to this growth together with availability of self-adjoint signed isometries reaching every spatial vector (Boosts). The latter is a condition on finite motions, distinct from the adjoint sign of a generator.

## Checks against actual solutions

| Constructed example | Orbit of second mark | Boosts | Joint cyclic test |
| --- | --- | --- | --- |
| Euclid.Line | exactly two rows | yes | fails |
| Signed example from bounded_six | escapes every finite batch | no | fails |
| Euclid.Complex | escapes every finite batch | yes | passes |

The middle row is [unbounded_without_cycle](OrbitRiseModels.lean). The same example has signed partners, exact comparison return, positive reproduction, unique radial closure, continuing history growth and the uniform finite-batch temperature test at reading 2. Thus even these simultaneous conditions leave the cyclic test open as an additional selection requirement. This result concerns the stated formal conditions. It does not rule out stronger requirements of the intended datum.

## Recheck and scope

Extract the source archive under the separate concise copy's verification directory. Keep the prior work-intrinsic-script-limits and work-intrinsic-phase-growth directories available. From work-intrinsic-reversal-axis run

```sh
python3 -B run_growth.py
```

The runner checks the predecessor fingerprints and the GrowthModel import, checks theorem names against all individual axiom queries, concatenates the sources in growth-modules.txt and appends GrowthReplay.txt. It uses Lean on standard input and does not build objects here. The old run_memory.py rechecks only the 12 Axis modules. See GROWTH-INVENTORY.md for the new theorem statements.

The audit rejects axiom, quotient, unsafe and partial dependencies, forbidden family suppliers and Mathlib. It replays the dependency closure in a fresh empty environment with trust level zero. The two reported intrinsic proofs also exclude field-model dependencies. The first excludes the script rule. The replay checks the two forms of proposition membership for the replayed proof set. Membership is obtained after proving each theorem, and supplies no way to discard a theorem's hypotheses or Lean's logical rules. The result does not certify the whole historical repository.

```text
Verified 66 declarations including 65 theorem roots in 19 modules
Replayed 14020 submitted declarations with 10341 proofs and 249 additional recursors
One closed path to full invariance and growth uses 3808 terms and the two-step criterion uses 3511 terms. Checked 14269 declarations at trust level zero.
Corrupted proof rejected
Verified 10341 verified-bit memberships each on the constructed table, on the countable complex model and universally under WholeComparison
Verified 10341 first-step and all radial fixed-state memberships each on the constructed table, on the countable complex model and universally under WholeComparison
```
