# One quarter-turn and two adjoint signs

[Main theorem](MotionFrameSolution.lean#L114) · [All new statements](frame-inventory.md) · [Expanded premises](frame-basis.md) · [Kernel log](frame-replay.log) · [Historical audit](frame-history.json)

This separate Lean development starts with a type of points, a comparison table `K : X → X → X → Prop` and three marks `e f o`. It proves two results at different levels. The first derives both generators and their common quarter-turn from tests on the table. The second characterizes when the same construction works on an arbitrary returned table by testing a single nonzero spatial direction.

## A geometric test for the product identities

Let \(h\) be the recovered spatial Hermitian form, linear in its first variable. Choose any nonzero \(v\). Ask whether some \(w\) passes **all three tests together**.

1. Every vector Hermitian-perpendicular to \(v\) is Hermitian-perpendicular to \(w\).
2. \(h(v,w)=-h(w,v)\).
3. \(h(w,w)=h(v,v)\).

[Projection](MotionFramePencil.lean#L66) proves that the first condition puts \(w\) in the one-dimensional scalar span of \(v\). It subtracts the projection of \(w\) onto \(v\) and uses anisotropy to show that the remainder vanishes. Write \(w=a v\). Cancelling the nonzero \(h(v,v)\) in the other two tests gives \(a^*=-a\) and \(a^2=-1\). [The converse holds](MotionFrameOrthogonal.lean#L83).

The second condition is orthogonality for the **real part** of the pairing. Lean checks that the recovered half-trace of \(h(v,w)\) is zero and that \(h(v,w)\) itself is nonzero. The ordinary pair of perpendicular axes in a real plane fails the first test. If scalar adjunction is the identity, no such pair can exist on a returned table. [Two orientations](MotionFrameSolution.lean#L69) remain whenever a solution exists, \(iv\) and \(-iv\), up to equality of recovered codes.

[The local equivalence](MotionFrameOrthogonal.lean#L100) identifies these tests with equality of the spatial parts of \(CBx\) and \(BCx\), and of \(C^2x\) and \(-B^2x\), at \(x=(s,v)\) with arbitrary \(s\). [The existence equivalence](MotionFrameSolution.lean#L96) goes further. One successful pair gives a single direction map that satisfies both full operator identities for every ordered pair of directions and every input vector. Conversely a global solution supplies a partner for any nonzero \(v\). This is an existence statement. Arbitrarily switching orientation from one direction to the next is not justified.

## Where the operators live

On the recovered homogeneous coordinates define
\[
P((t,x),(s,y))=ts^*+h(x,y),\qquad
N((t,x),(s,y))=ts^*-h(x,y).
\]
The operators are the hyperbolic boost \(B_v(t,x)=(h(x,v),tv)\) and compact generator \(C_{iv}(t,x)=(-h(x,iv),t(iv))\). These act on the common coordinate space. The signs depend on the form used for the adjoint.

| Generator | Positive form \(P\) | Indefinite form \(N\) |
|---|---|---|
| Hyperbolic \(B_v\) | Self-adjoint | Skew-adjoint |
| Compact \(C_{iv}\) | Skew-adjoint | Self-adjoint |

[One comparison](MotionFrameSigns.lean#L57) at the base and its spatial image determines the sign on either form for a nonzero direction. [The signs](MotionFrameOperators.lean#L43) then hold for all inputs. The zero operator satisfies both signs. With the same \(i\) in every direction, [the generator theorem](MotionFrameOperators.lean#L64) gives
\[
C_{iv}=iB_v,\qquad C_{iv}B_w=B_vC_{iw},\qquad C_{iv}C_{iw}=-B_v B_w.
\]

## Exactly what is imposed on the table

No phase, scalar field, Hermitian metric, operator, classification of symmetric spaces or temperature bound appears in [the input](MotionFrameHistory.lean#L61). It contains four substantial conditions. Only `mf_contacts` and `mf_input` are new definitions. The [expansion](frame-basis.md) shows their dependencies, including the older definitions and structure constructors.

* **Two-step contacts.** Write \(Q=\mathrm{Links}(K)\). Each point \(x\) aligned with \(e\) must either be \(o\) distinct from \(e\), or have an incident probe \(t\) distinguishing \(x\) among all aligned points. A pair of total, onto line motions \(M,N\) preserving all table labels in both orders must realize \(e\to z\to t\) with the same \(M\). Only at \(x=e\) is \(z\ne t\) required.
* **Orientation.** Each point can be moved into alignment by a relation preserving the paired probe tests.
* **Local exchange.** For each incident pair there is an incident pair with the readings of the two marks exchanged. The local choices can depend on the incident pair.
* **Reproduction.** Every entry of \(K\) agrees with the saturated joint reading reconstructed from \(K,e,f,o\). [Finite expansion of that proposed response](MotionFrameHistory.lean#L84) can replace this requirement in the presence of the other three.

[The origin proof](MotionFrameOrigin.lean) forces the exceptional point to have empty incidence row. [The exchange proof](MotionFrameExchange.lean) assembles the local exchanges up to equality of rows. [Exact equivalence](MotionFrameHistory.lean#L64) identifies all four tests with `ReturnsAt` plus `script_sign_history`. The latter means every finite nonempty history of linked pairs admits a fresh pair whose two legs each repeat twice to realize the corresponding leg of some earlier pair. Forgetting the marks gives `WholeComparison` plus this history condition.

[The recovered geometry](MotionFrameEntry.lean#L36) includes `Start`, the earlier incidence basis, the reciprocal partner, simultaneous reproduction, and growth preserving previous comparisons. [The original two legs](MotionFrameQuarter.lean#L75) can be used in any order. They preserve both forms, the dual kernels, quadrance and spread. Two steps give the intrinsic antipode and four recover the initial row. Distinct point names may still have the same row. [The thermal result](MotionFrameEntry.lean#L75) derives the relational bound, nondecay at the threshold, and responses arbitrarily far along the specified sequence. It gives no physical length or cosmological evolution.

[One closed witness](MotionFrameEntry.lean#L102) satisfies these tests. [A second](MotionFrameEntry.lean#L110) returns, grows and has asymmetric comparisons, yet fails the contact condition and has no such cycle. Thus ordinary finite growth and the history of transformations are different requirements. Deriving all four tests from a weaker formulation of the datum remains open. The results exclude identity scalar adjunction in the selected case. They do not establish analytic completeness, uniqueness of the complex numbers, or uniqueness of the full CH²/CP² geometry.

## Proof and assumption audit

The 11 modules contain **43 theorems and two definitions**. All 45 declarations have empty Lean axiom lists. The general results, excluding the two witness constructions, use 4,649 declarations, including 3,508 theorems. The abstract branch rejects the concrete field model namespaces. The two existence proofs and the separate recording checks use earlier models.

[The replay](frame-input.txt) submitted 14,459 declarations including 10,704 proofs to a fresh environment with no imports at trust level zero. Lean generated 253 additional recursors. The checker compared types, universe parameters and values, and rejected a corrupted proof. The primary source import graph contains no Mathlib or Drk. The earlier library loads classification modules during elaboration. The proof dependency check excludes all 37 modules listed in [forbidden.txt](forbidden.txt), including the four-family search, and checks all actual proof owners. [The machine inventory](frame-audit.json) distinguishes source imports, proof owners, direct dependencies and the four-test basis.

Each of the 10,704 proofs was separately recorded on the constructed table, the countable complex model and universally under `WholeComparison`, with verified-bit and first-step checks. A further check records every proof to arbitrary finite depth under `WholeComparison`. [The input and recovery rules](MotionFrameEntry.lean#L85) can be written and read back at every finite depth. Recording consumes a proof of the proposition, with its hypotheses intact. This verifies membership and recovery within Lean's logic. It does not construct Lean's own logical rules from the table.

### Historical statements

The pinned parent archive accounts for 7,343 distinct theorem names in 42 historical reports. Its three checks covered 4,625. The [separate supplement](replace/README.md) supplies 35 more proofs checked under their original names with matching types and universe parameters, including the cubic coefficient certificate. This brings the total to **4,660 names with an audited proof free of declared axioms**. This count includes generated lemmas and conditional statements. The historical checks can use Mathlib and Drk terms. Their totals are separate from the primary replay.

Of the other 2,683 names, 2,416 already involve declared axioms in dependencies of their statement types, 265 are set aside by the earlier helper-name filter, and two are the completeness statements `ConstructiveScope.derivation` and `ConstructiveScope.complete`. [The proof-search result](replace/Scope.lean#L685) reduces the last issue to removing double negation from successful code search on the specified closed, supported formulas. Double-negated proof existence is established. Unconditional extraction remains open.

## Rechecking

For a portable check of the sources, hashes, inventories and saved results, extract the archive and run in the extracted folder

```sh
python3 -B check_frame.py
```

For a fresh kernel check in the verification workspace with the pinned Lean 4.29.1 installation and prior compiled modules, run

```sh
ulimit -s 65520
python3 -B replay_frame.py
python3 -B replace/replay_replace.py
```

The scripts read earlier compiled modules without rebuilding them. The portable evidence check does not require Lean. The archive contains the parent source and evidence package. It omits compiled libraries and the Lean installation.
