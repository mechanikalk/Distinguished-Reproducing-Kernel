# Which kernels are selected?

**On a returning table the compact kernel and its partner are determined.** The [calibration theorem](ReturnDirectionKernels.lean#L40) compares two such tables with the same incidence on the same carrier. They agree entry by entry, including both partners, if and only if their uniform unit readings agree. With a common incidence and unit there is no further choice of either formula.

## What the starting test requires

[The kernel theorem](ReturnDirectionKernels.lean#L60) starts with a table K and the condition

```lean
∃ L, FullReply K L ∧ Expands K L
```

Here L is a candidate **reply to K**. The opposite sign is computed separately as `sh_table K`. A reply must come from a productive trial. The trial uses a constant row, an origin, motion along a distinguished axis, access to that axis by symmetries and a stable exchange. The evaluation tracks a comparison and a reference together. A finished round trip to the unit row sets the stopping point. Expansion checks preservation of every old observation and production of a fresh diagonal output on each nonempty finite batch.

These simultaneous requirements matter. Preservation of old relationships and a common unit by themselves have not supplied the trial and evaluation rules.

Write h for the recovered pairing. On the affine comparison geometry the two outputs are

\[
 K(x,y)=(1+h(x,y))^3,\qquad
 S(K)(x,y)=\operatorname{inv}_0\big((1-h(x,y))^3\big).
\]

Here \(\operatorname{inv}_0\) returns zero at zero and the multiplicative inverse elsewhere. The pole convention makes the table total. The proof starts with a ternary relation whose third argument is the output. Agreement means an equivalence for every triple. No function extensionality is needed.

The earlier degree check is worth separating from the new symmetry proof. In the archived predecessors, `kc_ball (sh_derive r).1` for a returning table r supplies an interior point x and its opposite a. For \(t=1+h(x,x)\), \(d=K(x,x)\), \(z=S(K)(a,x)\), testing independent natural powers gives

\[
 (t^m=d\;\land\;t^n z=1)\quad\Longleftrightarrow\quad(m=3\;\land\;n=3).
\]

The binary version is `uf_powers` in `ReturnUniformSelection.lean`. It assumes the simultaneous geometric return conditions and a successful evaluation. The full formula theorem is `uf_test`. Neither test takes a list of families. The stopping rule is a substantive part of the evaluation.

## What the whole table forces

* [Paired motions](ReturnDirectionBase.lean#L40) are total, onto relations M and N on point names. They may act differently on rows and columns. They leave output labels fixed. On a returning table [forward preservation suffices](ReturnDirectionTurns.lean#L39).
* [Three readings](ReturnDirectionRigid.lean#L96) resolve collisions of the cubic. The two legs transport the incidence tests that define addition. Comparing x, 2x and 3x against the same column then [recovers the pairing exactly](ReturnDirectionPairing.lean#L48). No linearity of the motions is postulated.
* [The two tables have the same paired motions](ReturnDirectionTransfer.lean#L74). The [general argument](ReturnDirectionTransfer.lean#L70) needs only mutual recovery by the row operation. It does not use the cubic, a field or a choice of a geometric family. The two signs also [agree on the existence of invariant directions](ReturnDirectionPolar.lean#L79).

## When does a live direction survive?

A direction survives when M takes some non-origin point to its own direction. Equality of incidence rows suffices to recognise the direction. This keeps the theorem valid without deciding equality on arbitrary point names. The [input inventory](directions-inputs.md) expands the test.

For a returning K, [the following tests are equivalent](ReturnDirectionTurns.lean#L86).

1. Every paired motion has a live invariant direction on the first leg. Exchanging the legs gives the corresponding conclusion for the second. The two directions may differ.
2. This holds just for [motions that move some direction and restore every direction after two applications](ReturnDirectionTurns.lean#L59).
3. Full finite growth holds. As established by `cl_finite_iff` in `ClosureBound.lean`, each nonempty finite batch can extend to one that stores the required comparison witnesses as well as the old observations and a new row.
4. Every recovered scalar has a square root. This is weaker than algebraic closure.

To see necessity, use the exchange \((u,v)\mapsto(av,u)\) for a nonzero scalar a. A partner makes this a symmetry. [Its square](ReturnDirectionSwapAxes.lean#L51) is dilation by a. A [fixed direction](ReturnDirectionSwapAxes.lean#L80) supplies a square root of a. Conversely, pull the two basis columns back through the second leg. The recovered pairing gives the coefficients of a two by two matrix. For a direction \((1,x)\) the equation becomes \(x(a+bx)=c+dx\). If b vanishes the second axis works. Otherwise [completion of the square](ReturnDirectionQuad.lean#L40) and the recovered inverse laws [give the required direction](ReturnDirectionEigen.lean#L52).

The [unmarked version](ReturnDirectionFixed.lean#L40) agrees with the earlier interior comparison criterion. The [thermal version](ReturnDirectionPolar.lean#L85) tests the other sign and is equivalent to the unit identity probe together with responses at every point at arbitrarily high indices of the stated dyadic sequence. The [one-cell version](ReturnDirectionFixed.lean#L55) connects to reaching each target by using the same motion twice.

## Examples and limits

* A [positive example](ReturnDirectionExamples.lean#L41) passes in both polarities and has a sequence of finite stages eventually containing each finite batch.
* The [real example](ReturnDirectionExamples.lean#L56) has a unique unit, expansion and all the 3/2 responses. A simultaneous quarter-turn on both tables lacks a live invariant direction. [Such a direction](ReturnDirectionQuarter.lean#L60) is equivalent to a square root of −1 and to the unit identity probe.
* A [different example](ReturnDirectionFourth.lean#L58) has the two kernels, unique unit, expansion, ordered products, decay threshold and integer responses. Here a self-adjoint a satisfies \(a^2=2\). An invariant direction of its exchange would give \(k^2=a\), so \(k^4=2\). The recovered norm would supply a missing 3/2 response at the unit. [The test fails](ReturnDirectionExamples.lean#L74) on both signs.

Thus the extra direction condition has a precise cost. It is not a consequence of ordinary expansion and a common unit. Whether a more primitive formulation of the datum forces the trial, its stopping rule and the stronger condition remains open. Neither uniqueness of the underlying incidence up to correspondence nor analytic completeness of the complex scalar field follows from these proofs. The affine kernel identification does not construct the full analytic spaces CH² and CP².

## Verification

The [inventory](directions-inventory.md) covers 59 theorems and nine definitions in 17 modules. Every root has an empty axiom list. The [kernel log](directions-replay.log) records a replay at trust level zero with zero initial imports, 8,510 submitted declarations including 6,453 proofs, and 93 additional generated recursors. The total is 8,603. A corrupted proof was rejected.

The [dependency audit](directions-audit.json) excludes Mathlib, quotient primitives, opaque declarations, placeholders, `propext`, `Quot.sound` and `Classical.choice` from this closure. The abstract results use 6,562 declarations. The four model results are checked separately from that count. The [finite record](ReturnDirectionFixed.lean#L65) includes the recovery and readback rules. Writing a proposition into such a record uses a proof of the proposition. Empty axiom lists leave theorem hypotheses and Lean's underlying proof rules in place.

The [historical inventory](directions-history.json) retains 4,908 of 7,343 earlier entries, leaving 2,435 open. New equivalences receive no automatic historical credit.

Run the offline integrity and inventory check, which includes the [preceding package](ReturnInterior.zip), with

~~~sh
python3 -B check_directions.py
~~~

For fresh elaboration with the compiled predecessors listed in [lean_path.txt](lean_path.txt) and an independent kernel replay, run

~~~sh
ulimit -s 65520
python3 -B replay_directions.py
~~~
