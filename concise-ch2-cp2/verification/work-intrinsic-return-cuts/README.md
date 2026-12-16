# Selection of the two kernels

[Selection from geometry](ReturnCutRecord.lean#L71) · [Recognition from one member](ReturnCutBlind.lean#L49) · [Interior exponents](ReturnCutBall.lean#L41) · [Countable model](ReturnCutSize.lean#L57) · [Inventory](cut-inventory.md)

## Exactly what is selected

On the project's admissible incidence geometry \(Q\), fix the unit \(e\) and write \(h(x,y)\) for the recovered Hermitian pairing. The uniquely determined **ordered pair of comparison tables** is

\[
 K_+(x,y)=(1+h(x,y))^3,\qquad
 K_-(x,y)=\frac{1}{(1-h(x,y))^3}
 \quad\text{when }1-h(x,y)\ne0.
\]

The full algebraic table stores zero at a pole. This convention concerns the extension of the table beyond the open ball. All equalities of tables in these results are pointwise equivalences of their ternary relations. No function extensionality is required.

The [existence and uniqueness theorem](ReturnCutRecord.lean#L71) starts with `dg_base Q e o`, previously proved equivalent to the existence of an auxiliary mark \(f\) satisfying `Start Q e f o`. Every successful trial on the same incidences and with the same unit gives these two tables. The competitor can choose its own auxiliary mark and origin. The origin is forced. The result needs neither the stronger cycle sentence nor a selection from four geometric families. It addresses the two-coordinate geometry encoded by the existing incidence tests.

### What is required of a candidate

The [trial](ReturnCutSelection.lean#L43) is stated on two ternary relations, including candidates that need not initially be single-valued. Its [expanded input](cut-inputs.md) gives the full dependencies.

1. The compact candidate passes the existing survey of the geometry, motions, probes and orbit observations. A walk through the unit orbit must exhaust the test and give the constant-row value. These are the project's substantive joint conditions.
2. The second candidate gives at least one answer at each entry. For each answer \(z=L(x,y)\), compare the opposite point with \(y\) in the compact table to get \(d=K(-x,y)\). Their product \(u=dz\) must act as the unit on both readings,
   \[
       ud=d,\qquad uz=z.
   \]

[Cancellation](ReturnCutProduct.lean#L47) forces \(u=1\) if \(d\ne0\), giving \(z=d^{-1}\). If \(d=0\) the second equation forces \(z=0\). Thus the test selects the reciprocal including the pole. [Both implications](ReturnCutSelection.lean#L47) relating this criterion to `Partners` are proved. The opposite-point comparison and both product identities express the coupling that is being tested. They have not been derived from the mere persistence of an old table.

The [restricted version](ReturnCutBall.lean#L56) accepts a candidate defined only on pairs of interior points. It asks for the product test just there and proves agreement at every interior pair. Exterior values are unrestricted. The interior is the one recovered from the given compact geometry.

## How much of one table suffices?

Call a position marked if its output is itself the index of a constant row. This defines the binary relation `KernelEdges` using the table alone. In the compact case these positions are zeros of the kernel. On the reciprocal side the positions are precisely the poles recorded as zero in the full table.

* [Sign](ReturnCutMask.lean#L39). A marked diagonal position exists exactly for the reciprocal member. Thus the binary relation alone distinguishes the sign in the extended tables.
* [Incidence](ReturnCutMask.lean#L52). Two corresponding binary relations on the same point names give the same underlying incidence. In the reciprocal case the proof uses the intrinsic opposite to recover it.
* [Unit](ReturnCutBlind.lean#L49). Retain just the value of a constant row as well. If two admissible pairs match these observations on one member each, then their signs, units, origins and **both full tables** agree. Conversely, those agreements reproduce the observations. This result needs no initial identification of the auxiliary axes. The [single-member theorem](ReturnCutBlind.lean#L76) follows.

This argument about erased labels applies to the full algebraic tables. Restricting the reciprocal table to the open ball discards its poles. The independent exponent test below works even there.

## Why the cubic is detectable in the interior

For a nonzero point \(x\), put \(t=1+h(x,x)\), \(d=K_+(x,x)\) and \(z=K_-(-x,x)\). Lean proves \(dz=1\) and, for independently varying natural numbers \(m,n\),

\[
    t^m=d \ \land\ t^n z=1
        \quad\longleftrightarrow\quad m=3\ \land\ n=3.
\]

[The result](ReturnCutEvery.lean#L40) holds for every nonzero \(x\) and its intrinsic opposite. It uses the strict growth of powers of a live diagonal answer established upstream. No monotonicity of arbitrary scalars is needed. At the unit this gives \(2^3=8\) and its reciprocal [at the opposite input](ReturnCutSelection.lean#L91).

[The interior construction](ReturnCutInterior.lean#L36) realizes a nonzero point with \(h(x,x)=1/2\). Its opposite is interior as well. In ordinary coordinates the two readings here are \(27/8\) and \(8/27\), so both exponents are tested away from the boundary. The [interior theorem](ReturnCutBall.lean#L41) states the test in recovered point arithmetic. This distinguishes powers at a single comparison. The proof of agreement on **all** cells relies on the joint trial conditions, since a single value cannot determine an arbitrary function.

## What the selected kernels leave open

The selected functional forms make sense on several scalar systems. The distinction appears even with a fixed unit throughout all finite evaluations.

* The [symmetric example](ReturnCutModels.lean#L42) has the signed pair and a greatest bound at every live point, with \(K_+(x,y)=K_+(y,x)\). It fails the stronger return.
* The [missing-bound example](ReturnCutModels.lean#L60) has both kernels, the normalized operator products and the ability to match or improve on every finite history at fresh rows. There is no greatest bound at the unit endpoint.
* The [full model](ReturnCutModels.lean#L72) satisfies the stronger return and has a surjection from the natural numbers onto the points. The [diagonal argument](ReturnCutSize.lean#L57) proves that any decoding of those points into binary streams misses at least one stream. This precludes identifying this entire carrier with the usual continuum of points. The strong return alone therefore cannot characterize the standard complete complex spaces. There is no claim about uniqueness of a smaller algebraic model.

### The exact gap between finite tests and a limit

In the [previous package](ReturnFibre.zip), the spread \(s=1-q\) is normalized overlap. For a live endpoint \(x\), put \(t=s(o,x)\). Consider all intermediate points realizing two leg spreads \(b,c\) with \(bc=t\). The arithmetic means \(a=(b+c)/2\) are compared in the order of represented norms. Their squares satisfy \(a^2\succeq t\).

1. **Finite comparisons always have a common refinement.** Given means \(a,b\) from two trials, set \(c=(ab+t)/(a+b)\) and \(d=t/c\). [Both new legs](ReturnCutMeet.lean#L36) lie below each of the two old means. Their product is \(t\). An [actual point](ReturnCutDirected.lean#L39) realizes them. [Finite induction](ReturnCutFinite.lean#L40) gives a point meeting all comparisons in any finite list. Requiring it to avoid a second arbitrary finite list is [equivalent to a nonzero skew scalar](ReturnCutJoint.lean#L53).
2. **Any greatest lower bound is attained.** Let \(h\) be a greatest lower bound on the means. No positivity or witness is required in the [definition](ReturnCutBounds.lean#L44). Since \(t\) is a lower bound, \(h\) lies in the positive interval between \(t\) and the unit. For any two means \(a,b\), [multiplication and square-order reflection](ReturnCutCross.lean#L36) give \(ab\succeq t\). Thus \(t/a\) is a lower bound for each \(a\), so \(t/a\preceq h\). Consequently \(t/h\) is also a lower bound. The [realized pair](ReturnCutRoot.lean#L55) with legs \(h,t/h\) has mean at least \(h\), forcing \(t/h=h\). The root and the point realizing it are derived.
3. **At each live endpoint**, existence of that greatest bound is [equivalent to the thermal response at indices 3 and 2](ReturnCutJoint.lean#L49). On returning charts, the [full strong sentence](ReturnCutJoint.lean#L60) is equivalent to fresh finite refinements and the existence of these specific bounds. This is a characterization of the missing condition. The proof does not assume an external completeness principle.

These statements use the chart's measured spreads and its partial order. The physical interpretation of a temperature and an absolute length scale is outside these theorems.

## Verification

The [inventory](cut-inventory.md) covers 46 new theorems and five definitions in 21 Lean modules. All 51 axiom lists are empty. The [trial expansion](cut-inputs.md) contains 43 project definitions, including the two new definitions of the trial and the product test. No cube, power, inverse, family classification or downstream return theorem is an input to that test. The test does use the existing two-section geometry, its orbit comparisons and projective multiplication.

Two Lean 4.29.1 runs on the same installation, one with a fresh directory of the package sources, produced byte-identical [combined inputs](cut-input.txt), [logs](cut-replay.log) and [audits](cut-audit.json). Each checked 8,024 submitted declarations including 6,033 proofs, along with 102 generated recursors, starting in an empty kernel environment at trust level zero. Each rejected a corrupted proof. The checked dependency closure uses no Mathlib, Drk, quotient primitives, opaque declarations, placeholders, propositional extensionality, classical choice or quotient soundness. Lean's type theory and kernel remain the proof foundation.

The abstract proofs use 6,119 declarations and exclude the concrete field models. Separate reports check that the trial classification, interior exponents, recognition from one table, and finite comparison and attainment results do not rely on the strong return sentence or normalized operator products. The [recording theorem](ReturnCutRecord.lean#L43) puts the results and the readback rule into the earlier record at every finite depth. Recording a conditional theorem retains its hypotheses.

The [historical ledger](cut-history.json) remains at 4,908 of 7,343 statements, with 2,435 outstanding. Historical comparisons in the archived parent can use external libraries and standard axioms. They play no part in the intrinsic proofs.

For offline checks of this archive and its parent, run

```sh
python3 -B check_cut.py
```

For another kernel replay with the Lean installation and compiled dependencies in [lean_path.txt](lean_path.txt), run

```sh
ulimit -s 65520
python3 -B replay_cut.py
```
