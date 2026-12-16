# What selects the two kernels?

**The current law selects both formulas on a marked incidence structure. It admits inequivalent full tables.** The [selection theorem](ReturnTriangleRecord.lean#L51) gives the formulas and an additional way to recover their entries. The [two examples](ReturnTriangleRecord.lean#L68) satisfy that theorem and disagree on whether the doubled unit is ever a compact output.

For the recovered pairing \(h\), the two tables give

\[
 K_+(x,y)=(1+h(x,y))^3,\qquad
 K_-(x,y)=\operatorname{inv}_0((1-h(x,y))^3),\qquad
 \operatorname{inv}_0(0)=0.
\]

The last equality is the existing table convention at the pole. Projective measurements still require a nonzero denominator. The preceding results `rf_signed` and `rf_degree` establish how the joint response and its reverse force these readings, including the two natural exponents. The marked law includes incidence, motion and calibration conditions. Deriving those conditions and the observation rule from preservation, growth and a constant unit alone remains open.

Changing the admissible unit on a fixed incidence moves the two kernels together by a symmetry. Across incidences, the [previous package](ReturnSubplane.zip) gives a common generated plane in every solution. A larger plane may contain an additional cube root of two. The common plane can be proper even after including both kernel evaluations, quadrance and spread. Thus identifying the full analytic CH²/CP² geometry requires an argument beyond the current algebraic tests. The counterexample concerns this specific law.

## Which measurements suffice?

Compare two triangles \((o,x,y)\) and \((o,u,v)\) with the same marked origin. Let \(t_\pm\) denote the project's signed spread, complementary to its quadrance. Each equality below requires a defined reading on each triangle.

| Edge | Matching readings |
| --- | --- |
| First radial edge | \(t_+(o,x)=t_+(o,u)\) |
| Second radial edge | \(t_+(o,y)=t_+(o,v)\) |
| Opposite edge | \(t_+(x,y)=t_+(u,v)\) and \(t_-(x,y)=t_-(u,v)\) |

[Each radial equality](ReturnTriangleRadius.lean#L63) fixes both signed diagonal values. The normalization on the opposite edge then agrees. [Clearing that denominator](ReturnTriangleJoint.lean#L54) recovers the two products of a signed form and its adjoint. In field notation, the products are \((1+p)(1+p^\dagger)\) and \((1-p)(1-p^\dagger)\), where \(p=h(x,y)\). Together they determine the sum and product of \(p,p^\dagger\). The [incidence proof](ReturnTriangleJoint.lean#L78) recovers the pair up to exchanging its two entries. Consequently **one order works simultaneously for both kernels**. Either both outputs agree with the outputs at \((u,v)\), or both agree with those at \((v,u)\). [Quadrance works as well](ReturnTriangleQuad.lean#L72). The result is local to the compared edge. It does not choose a global orientation from a collection of unordered readings.

[Omitting either sign on that edge](ReturnTriangleReadout.lean#L50) can lose the corresponding kernel value, even allowing reversal and giving the radial readings of both signs. This holds in every solution. The [field witnesses](ReturnTriangleExample.lean#L92) have one zero Hermitian pairing and one nonzero pairing. The [transfer argument](ReturnTriangleWitness.lean#L51) puts such triangles inside any returning plane via the common generated plane. [Transport](ReturnTriangleBridge.lean#L72) carries the result back to the actual point names, allowing different names for the same row. The proof uses no classification by families and adds no condition to the return law.

## Determinants and cyclic products

The [Gram identity](ReturnTriangleGram.lean#L119) is for three affine lifts over a field with the project's involution and field laws. For each sign, on the domain where the three diagonal forms are nonzero, write \(D\) for the normalized determinant, \(\eta\) for the pair reading and \(\omega\) for the normalized cyclic product. Then

\[
 D=1-\eta_{xy}-\eta_{yz}-\eta_{zx}+\omega+\omega^\dagger,
 \qquad \omega\omega^\dagger=\eta_{xy}\eta_{yz}\eta_{zx}.
\]

For fixed pair readings [equality of determinants is equivalent to equality of cyclic products up to conjugation](ReturnTriangleGram.lean#L160). A [zero product](ReturnTriangleZero.lean#L58) forces equality. The compact readings \((0,1/4,1/4)\) [occur and force determinant \(1/2\)](ReturnTriangleZero.lean#L70). Other readings [permit unequal determinants](ReturnTriangleDataGram.lean#L106). For triangles anchored at the origin the four readings above [recover both normalized determinants and both cyclic products up to a common conjugation](ReturnTriangleRecover.lean#L80).

## Verification and limits

[Finite recording](ReturnTriangleRecord.lean#L84) includes the selected formulas, the measurement theorem with its witnesses, and the recording rules at arbitrary finite depths. Recording retains the hypotheses of each proposition. The proofs use Lean's inference rules.

The [inventory](triangles-inventory.md) lists all 76 new theorems and eight definitions in 17 modules. The [input definitions](triangles-inputs.md) describe the spread comparison. All new declarations have empty axiom lists. The [kernel replay](triangles-replay.log) submitted 9,275 declarations including 7,066 proofs. With 102 additional recursors, Lean checked 9,377 declarations from an empty environment at trust level zero. A deliberately corrupted proof was rejected. The checked dependency closure excludes Mathlib, opaque declarations, placeholders, quotient primitives, classical choice and propositional extensionality.

The [audit](triangles-audit.json) gives the full signatures and overlapping dependency sets.

| Key | Count | Scope |
| --- | ---: | --- |
| basis | 62 | A common signed spread |
| plain | 66 | Four readings and the failure upon omitting a sign |
| direct | 2,146 | 19 new declarations independent of concrete field models |
| weak | 2,281 | Gram, conjugacy and zero-product results |
| chain | 2,316 | Field recovery and the two families of explicit witnesses |
| readings | 8,584 | Recovery and ambiguity in every solution |
| operators | 9,125 | Two inequivalent examples and finite recording |

The [comparison with earlier statements](earlier-triangles.md) accounts for 53 named triangle theorems and 32 auxiliary entries. The native results have different types. The [historical ledger](triangles-history.json) remains at 4,908 of 7,343, leaving 2,435 exact statements unresolved.

Run the offline inventory and archive checks with

~~~sh
python3 -B check_triangles.py
~~~

Fresh elaboration uses the local Lean 4.29.1 toolchain and compiled predecessors on the [recorded search path](lean_path.txt). The separate kernel replay starts from an empty environment.

~~~sh
ulimit -s 65520
python3 -B replay_triangles.py
~~~
