# Reading the compact chart from the hyperbolic interior

[Operator signs](DualChartSigns.lean#L65) · [Product laws](DualChartDirections.lean#L36) · [Return to the binary datum](DualChartEntry.lean#L37) · [Closed example](DualChartEntry.lean#L60) · [All statements](chart-inventory.md)

## Which generator belongs to which form?

Write \(P\) for the positive form and \(N\) for the form with opposite spatial sign. Write \(B_v\) for the hyperbolic boost generator and \(C_v\) for the compact rotation generator. These are the homogeneous actions in the recovered two-coordinate chart. For \(v\ne0\), the following signs are forced.

| Generator | Positive form \(P\) | Indefinite form \(N\) |
|---|---|---|
| \(B_v\) on the hyperbolic side | self-adjoint | skew-adjoint |
| \(C_v\) on the compact side | skew-adjoint | self-adjoint |

The two generators have opposite adjoint signs when compared against one fixed form. Each generator is skew-adjoint for the form of its own geometry. In particular, the word “self-adjoint” needs a specified pairing.

[One test pair](DualChartSigns.lean#L48) suffices to check the global adjoint law for each of these generators. Use \(x=(0,v)\) and \(y=(1,0,0)\). The first coordinates of \(B_v x\) and \(C_v x\) are opposite and nonzero. Testing against \(y\) distinguishes the signs for both forms. The earlier global identities supply the correct signs. The new result excludes all four incorrect ones, including for directions other than the axes. The zero direction is excluded because the zero generator satisfies both laws.

## Which part selects a complex structure?

On a chart satisfying `ReturnsAt`, there are two simultaneous product identities for a direction map \(D\). In ordinary notation these are

\[
 C_{Dv} B_w=B_v C_{Dw},\qquad C_{Dv} C_{Dw}=-B_v B_w .
\]

[The classification of all solutions](DualChartDirections.lean#L36) says that these identities hold precisely when \(D\) acts in every direction by the same phase \(i\) read from the interior. [The action](DualChartOperators.lean#L45) then satisfies \(C_{iv}=iB_v\). No linearity of \(D\) is imposed.

The [interior test](DualChartPhase.lean#L41) takes three readings in each order of a pair \(u,v\). Decode each triple to a pairing as explained below and double it. Call the two results \(i,j\). Test

\[
ij=1,\qquad i+j=0 .
\]

Reversing the order [supplies the adjoint](DualChartPhase.lean#L56), so \(j=i^*=-i\) and \(i^2=-1\). The test uses scalar sum and product, with no conjugation condition on the pair. Conversely, start with an orthogonal output pair of the compact table and let \(i\) be its first label. [Construct a vector](DualChartPhase.lean#L106) \(v\) of squared norm \(1/2\), then form \(u=iv\). Both are interior and the pairing is \(i/2\). This only needs a vector with a given norm. It avoids taking a positive square root of two. If the radial map is also available, [normalizing the phase and the reference unit](DualChartPhase.lean#L80) gives this same pairing. Once one pair passes, exactly [two distinct first labels](DualChartDirections.lean#L77) are possible. Either orientation works. The adjoint sign table alone also holds over real scalars. The [product test](DualChartDirections.lean#L55) detects a nonzero skew scalar, [ruling out trivial scalar conjugation](DualChartDirections.lean#L60). Neither result requires a temperature premise.

The [joint return](DualChartDirections.lean#L70) on an existing chart is equivalent to total normalization together with existence of one such interior pair. The equivalent [operator criterion](DualChartOperators.lean#L37) uses total normalization and existence of a direction map solving both identities. These equivalences derive conditions from a common return in one direction and reconstruct that return in the other.

## A single correspondence for all rows

For each compact affine point \(x\) choose the positive factor \(a\) satisfying \(a^2=1+\langle x,x\rangle\). Define the image \(u\) by \(x=au\). [Existence at each point](DualChartRoot.lean#L77) is equivalent to the earlier temperature response with exponents \(3,2\). A norm witnesses the sign. The proof calls no numerical square root function.

The [image](DualChartGram.lean#L56) has squared norm equal to compact quadrance from the origin. Its gap equals compact spread. Thus

\[
\langle u,u\rangle=\frac{\langle x,x\rangle}{1+\langle x,x\rangle},\qquad
1-\langle u,u\rangle=a^{-2},\qquad
K_-(u,u)=a^6=K_+(x,x).
\]

Every interior point [has a preimage](DualChartInverse.lean#L34) under the joint return. [The inverse weight](DualChartWeight.lean#L61) is determined by the positive gap. Equal incidence rows correspond exactly to equal incidence rows, [in both directions](DualChartInverse.lean#L71). This gives a bijection of rows without selecting a representative for a repeated name. It concerns the compact **affine chart**, with no points at infinity added.

## Five hyperbolic readings determine a compact entry

Take corresponding pairs \(x=au,\ y=bv\). The [decoder](DualChartDecode.lean#L36) uses only the recovered scalar operations and the following labels.

1. \(K_-(u,u)\) and \(K_-(v,v)\) determine the positive weights \(a,b\) by [unique positive sixth roots](DualChartSixth.lean#L39).
2. \(K_-(u,v),K_-(u/2,v),K_-(u/3,v)\) determine \(h=\langle u,v\rangle\). Undoing the reciprocal convention and multiplying by \(k^3\) gives \((k-h)^3\) at \(k=1,2,3\). [The three cubes together](DualChartProbeScalar.lean#L87) determine \(h\) without choosing a cube root. All auxiliary inputs [stay inside the ball](DualChartProbeMain.lean#L46).
3. [The two scaling laws](DualChartGram.lean#L47) yield \(K_+(x,y)=(1+abh)^3\).

This is a sufficiency result. It makes no minimality claim for five readings. It does not equate the two mixed entries. The point relation and the recovered arithmetic are used to locate the probes and interpret their labels. A bare list of numbers without those operations does not supply the construction.

## What returns to the datum?

[The main derivation](DualChartRaw.lean#L66) takes the earlier binary tests at the marked points. It proves the phase count, the complete row correspondence and equality of the reconstructed table with the compact cubic. The [reconstructed table](DualChartRaw.lean#L93) also returns the original incidence and passes the relational test on its own links. The [unmarked equivalence](DualChartEntry.lean#L37) uses only that incidence agreement and the relational test in reverse.

[The recording theorem](DualChartEntry.lean#L47) stores the input, these conclusions and the recording rule at every finite depth. Recording a proposition takes a proof. It does not manufacture the proof or remove a kernel rule. A [closed witness](DualChartEntry.lean#L60) has repeated point names, strict growth at every finite stage, a reconstructed table and a representation supporting the operator products.

The [input inventory](chart-basis.md) still has 18 project definitions, one structure with its constructor, and 13 core logical declarations. No new definition belongs to that input. Its hypotheses include symmetry, an isolated origin, the parallel displacement and the simultaneous recurrence of directions and motions. The argument uses no catalogue of geometric families. It does not prove that mere preservation of a comparison table forces those hypotheses, that the fixed scalar field is complete, or that all solutions are isomorphic to the classical complex spaces.

## What Lean checked

* The [inventory](chart-inventory.md) covers 70 theorems and 14 definitions across 20 new modules. All 84 axiom lists are empty. The [kernel log](chart-replay.log) reports 14,763 submitted declarations including 10,911 proofs and 250 additional generated recursors, for 15,013 declarations checked. The fresh kernel starts with zero imports at trust level zero. It rejects a corrupted proof. Two runs including a separate source copy produced byte-identical inputs, logs and JSON reports.
* The [audit](chart-audit.json) separates the 4,959 declarations needed for the abstract results, including 3,756 proofs, from the larger replay including the model and proof recording. The main proof dependency closure has no Mathlib, Drk, primitive quotients, opaque declarations, standard Lean axioms or placeholders. The elaborator and audit program run in the installed Lean environment. Empty axiom lists are relative to Lean's type theory.
* The [proof dependencies of eight operator results](operator-dependencies.json) comprise 3,184 declarations already covered by the main replay. Their proofs use neither the temperature namespace nor the total radial map. The geometric tangent and area test called `Polar.Response` is distinct from `Temperature.Response`. [The separate inspection](operator_scope.py) checks the full namespace.
* The recording checks take all 10,911 proof types with their binders intact. They check the propositions on constructed models and under the universal recording rules. A recorded conditional statement remains conditional.
* The [historical inventory](chart-history.json) tracks the same 7,343 earlier names, including helpers and conditional theorems. Strict credit remains at 4,908. The remaining 2,435 include 2,271 in the type group, 162 equalities of propositions and two search statements.
* The [separate historical audit](types/README.md) now tests 35 exact statements. Its comparison proofs still reach quotient soundness, propositional extensionality or both. Making the dependencies explicit permits conditional replay. The supplement uses historical Mathlib and Drk definitions. The new [inverse criterion](types/RawInverse.lean) on pairs of rational Cauchy sequences has empty axiom lists. None of the supplement enters the main replay or changes strict historical credit.

## Verification

Run the saved-evidence checks from this directory with Python's standard library.

```sh
python3 -B check_chart.py
```

For new kernel runs, the compiled parent workspace and Lean 4.29.1 are external dependencies. The archive contains the source and pinned parent archive, with paths recorded in [lean.sh](lean.sh) and [lean_path.txt](lean_path.txt).

```sh
ulimit -s 65520
python3 -B replay_chart.py
python3 -B operator_scope.py
python3 -B types/replay_types.py
```
