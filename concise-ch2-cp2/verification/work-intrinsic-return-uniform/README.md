# What selects the two kernels?

[Evaluation rule](ReturnUniformReply.lean#L40) · [Independent powers](ReturnUniformSelection.lean#L41) · [Unit test](ReturnUniformMeter.lean#L55) · [Incidence classification](ReturnUniformSelection.lean#L73) · [Inputs](uniform-inputs.md) · [Inventory](uniform-inventory.md)

## What is unique

Take the simultaneous return geometry on a binary relation \(Q\), with a calibrated unit \(e\) and origin \(o\). Two names represent the same row if they have the same incident columns. The output of each kernel is also a point. Agreement of tables means pointwise equivalence on all three arguments.

[uf_reply](ReturnUniformReply.lean#L40) tests a proposed pair \(K,L\). It passes to a presentation with one name per row, carries \(e,o\) over, and starts with the sparse seed. The seed records output \(o\) on incidence and output \(e\) on the origin row. A productive full reply generates a comparison table \(T\). The earlier row operation \(S\) applied to \(T\) generates the second table. The correspondence must carry \(K,L\) to \(T,S(T)\), including every output. Neither a list of candidate geometries nor an exponent is supplied. The full reply rule uses substantive geometric and stopping tests. In particular, JointTrack advances the candidate reading and a reference reading together. JointStop recognizes a finished scan of round trips that has returned to the unit row. The common stopping point constrains which labels can be emitted.

* [uf_test](ReturnUniformReply.lean#L48) proves that passing this evaluation is equivalent to agreement with the two signed formulas below. The proof constructs a row presentation for existence. For uniqueness it takes an arbitrary presentation and productive trial, descends the geometry through that correspondence, and applies the sparse seed theorem. One cannot infer the exponent solely from the older definition of an admitted table, which already mentions the cubic.
* [uf_powers](ReturnUniformSelection.lean#L41) checks the degrees on the original point names. For a nonzero interior point \(x\) and its interior opposite \(a\), write \(t=1+h(x,x)\), \(d=K(x,x)\), and \(z=L(a,x)\). The proof gives \(dz=1\) and, for independent natural numbers \(m,n\),
  \[
  (t^m=d\ \land\ t^n z=1)\quad\Longleftrightarrow\quad(m=3\ \land\ n=3).
  \]
  This is a degree test on actual outputs. The whole table identification comes from the full reply theorem.
* [uf_common](ReturnUniformMeter.lean#L55) compares two admissible pairs on the same \(Q\) even with different initial marks and displacements. One common diagonal spread reading, at any two points, is equivalent to equality of both complete tables. In fact, [each diagonal reading](ReturnUniformMeter.lean#L39) is exactly the corresponding unit.
* [uf_select](ReturnUniformSelection.lean#L73) compares two geometries. The existence of a total onto correspondence preserving and reflecting incidence is equivalent to the existence of one carrying the compact table. It is also equivalent to the existence of a single such correspondence carrying both kernels, the unit and origin, the recovered operations and both signs of quadrance and spread. The correspondence may need to be adjusted to align the units.

For the recovered pairing \(h\), the formulas are

\[
 K(x,y)=(1+h(x,y))^3,\qquad L(x,y)=(1-h(x,y))^{-3}.
\]

The second formula is valid away from the pole. The extended algebraic table gives zero at the pole. For instance, a unit pair has compact value eight, since its pairing is one. Compressing every nonzero output to the unit changes that value to one. The statement concerns the affine comparison geometry. Analytic continuation, points at infinity and completeness of the scalar system are separate issues.

## What the binary input supplies

[uf_datum](ReturnUniformCriterion.lean#L35) asks for an instance of the previous geometric base and no self-incidence. It contains no demand for a growing orbit. The base still uses symmetric incidence, a trial displacement preserving and reflecting projection agreement, a contact alternative, simultaneous paired walks, alignment by incidence symmetries and a transverse turn with crossed tests. The [expanded definitions](uniform-inputs.md) give the exact quantifiers. Bare preservation of past relationships has not supplied these conditions.

[uf_iff](ReturnUniformNormalize.lean#L93) proves that, given a trial base, some choice of marks and motion admits the earlier growing return exactly when there is no self-incidence. Thus absence of loops replaces the growth test for **existence somewhere**. At the original marks [uf_calibrated](ReturnUniformNormalize.lean#L53) instead requires contact of the unit with its additive inverse. [uf_exists](ReturnUniformSelection.lean#L54) identifies the binary inputs that admit a returning pair. [uf_solution](ReturnUniformCriterion.lean#L57) exhibits a recalibrated unit on the same axis, the same origin, exact reproduction and strict growth at every starting point. Its recording theorem retains the hypotheses of the recovery rule.

## Why recalibration is possible

1. Before any growth condition, [parallel motions are rigid](ReturnUniformRigid.lean#L70) once their outputs are fixed on two different rows. [Centred motions have partners](ReturnUniformRigidPair.lean#L48). The compensated displacement gives [translations](ReturnUniformSlides.lean#L81). These and [four crossing directions](ReturnUniformFour.lean#L129) give the [abelian additive group on rows](ReturnUniformAddition.lean#L39), including inverses. The argument works for either polarity.
2. [Paired square roots](ReturnUniformSquare.lean#L64) and [commutation](ReturnUniformExchange.lean#L60) give an action interchanging two incident axial points. It fixes their sum. If the sum is live, rigidity forces the action to fix all rows, giving a self-incidence. Otherwise the two points are [additive inverses](ReturnUniformExchange.lean#L82).
3. In the inverse case, move the reference to one of those points. [Transport of the base](ReturnUniformChange.lean#L125) and the contact test give [return on the original axis](ReturnUniformNormalize.lean#L78). At fixed marks [all compatible displacements](ReturnUniformRigidFreeze.lean#L62) progress, or they all stop at the same unique point.

## Why the hypotheses matter

* [A competing evaluation](ReturnUniformMeter.lean#L75) alternates with period two under the row operation. It preserves every recovered compact quadrance and spread and the unit on every diagonal throughout all finite iterations. The initial value at the unit pair differs from the genuine one. No stage can be the compact answer to the full evaluation test on the same geometry, even after changing marks. This example compresses nonzero labels and so fails to preserve all the original comparison values.
* [Every returning geometry](ReturnUniformDoubleGrowth.lean#L61) admits another trial mark with perpetual growth from zero and a stationary point elsewhere. Changing the displacement cannot rescue that mark. A [sign-reversed example](ReturnUniformFlipHistory.lean#L101) gains a new row and a previously unoccupied comparison column at every step from zero. It has a self-incidence, so no mark on that relation works.
* [A countable solution](ReturnUniformSize.lean#L84) satisfies the binary input. No incidence correspondence from it can reach a target that realizes every predicate on natural numbers by tests constant on equal rows, even on a subset. The proof uses a [diagonal predicate](ReturnUniformSize.lean#L40) and no choice of representatives. The [relational version](ReturnUniformSize.lean#L66) also permits multiple codes per predicate. This does not construct a second solution with that property or formalize the analytic complex plane. It shows why the full continuum cannot simply be inferred from the algebraic laws. A possible uniqueness target would be a suitable completion of the recovered geometry.

## Verification

Lean 4.29.1 checked 102 theorems and four definitions in 29 modules. All 106 have empty axiom lists. The [replay log](uniform-replay.log) records 8,502 submitted declarations including 6,460 proofs and 102 additional generated recursors, making 8,604 checks in an initially empty kernel at trust level zero. The replay rejected a corrupted proof and checked recording at finite depths. This uses Lean's kernel and proof theory. Recording a conditional theorem preserves its hypotheses.

The [dependency audit](uniform-audit.json) excludes Mathlib, quotient primitives, opaque declarations, placeholders and the three standard axioms. General results use 6,078 declarations without the concrete model fields. The additive result uses 329 declarations. The reply definition uses 83, including the geometric scan and stopping rules, with no dependency on powers, the signed kernel formulas or admission as a returning table. The binary input expands to 15 project definitions, two structures with their constructors and 13 logical declarations. The [historical ledger](uniform-history.json) still retains 4,908 of 7,343 earlier statements. The 2,435 remaining statements are tracked separately.

The [parent archive](ReturnGrow.zip) supplies the earlier theorem packages. Run the offline integrity and inventory checks with

~~~sh
python3 -B check_uniform.py
~~~

For a fresh combined replay with the local Lean installation and compiled predecessors listed in [lean_path.txt](lean_path.txt), use

~~~sh
ulimit -s 65520
python3 -B replay_uniform.py
~~~

The elaborator loads local modules. The new kernel checks the required declarations again with zero imports.
