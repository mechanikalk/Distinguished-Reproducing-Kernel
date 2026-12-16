# What comes from the formal datum?

[Formal input](ReturnParallelLabDatum.lean#L38) · [Recovery](ReturnParallelTower.lean#L39) · [Scalar laws](ReturnParallelArithmetic.lean#L41) · [Finite growth example](HamiltonInternal.lean#L41) · [Proof scopes](scopes.md) · [Local signatures](inventory.md)

**The recovery theorem has one mathematical premise, `pmx_datum Q`.** Here `Q : X → X → Prop` is a binary incidence table on an arbitrary type. The two cubic comparison tables come from this same relation at an eligible reference. Their formulas are fixed there up to pointwise agreement. The [equation](ReturnParallelLabDatum.lean#L68) specifies the eligibility condition. Uniqueness of the relation itself, of the eligible reference and of a complete analytic CH²/CP² realization does not follow.

This is a separate successor to the contact-projection work. The [equivalence](ReturnParallelLabDatum.lean#L55) preserves exactly which relations pass the earlier `cpx_datum` test. The [marked equivalence](ReturnParallelLabDatum.lean#L45) keeps the reference, origin candidate and displacement, using an available distinguishing pair.

## What is supplied

The input has [17 project definitions](scopes.md#what-enters-the-datum) and 13 Lean logical declarations including constructors. No theorem occurs in that graph. The definitions give names to substantial simultaneous requirements.

1. The incidence table is symmetric. A total, onto [displacement](ReturnParallelLabShift.lean#L36) carries the designated origin candidate to the reference. It carries equal readings along every occupied direction to equal readings. At each step either the old label contacts the reference or the new label contacts a radial probe of the reference.
2. The [base](ReturnParallelLabRead.lean#L37) supplies a transverse direction that is silent on the reference axis, a turn to the reference, a radial transport and uniqueness test, and turns for the reference contacts. Contacts that become silent on the transverse direction after displacement must admit a common turn. [Reflection](ReturnParallelLabRead.lean#L71) then follows for every total onto forward map once the distinguishing pair is available. This changes the contact test used to recover reflection. The previous unmodified test with reflection simply deleted remains a separate question.
3. The [recurrence clause](prior/projection-input.txt#L12145) applies at stationary labels. It asks for a positive comparison missing there that occurs elsewhere and recurs two steps later.
4. A single pair of line motions preserves positive comparisons and distinguishes its forward and backward readings at the reference. For each other paired motion the specified two orders must have a common positive contact. The same distinguishing pair is used in every product trial.

## What the product test does

[Before running the product trial](ReturnParallelArithmetic.lean#L41), a chart already has ring laws, square roots, unique two-sided inverses away from zero, a root of −1 distinct from its adjoint and the nonvanishing norm-sum law. This theorem takes the base, recurrence and a distinguishing pair. It identifies three equivalent statements on that chart.

* The specified product trial passes for every paired motion.
* Every two skew-adjoint scalars commute.
* All scalar products commute.

[Full scalar recovery](ReturnParallelArithmetic.lean#L82) also gives a skew phase. These arithmetic proofs use no natural numbers, Booleans, finished kernel formulas or concrete field. The [signed Gram formulas](HistoricalGramRecovery.lean#L90) and [projection coefficients](HistoricalGramProjection.lean#L102) use the equivalent contact input. In the chart write \(D=H(x,x)H(y,y)\) and \(C=H(x,y)H(y,x)\). On the nonzero domain, quadrance and spread are the unique solutions of \(qD=D-C\) and \(tD=C\). Their sum is one and they are self-adjoint. This calculation uses both signs. The identification with the old homogeneous complex-vector construction remains open.

[Full recovery](ReturnParallelTower.lean#L39) gives the two returned faces, their common measurements, the arithmetic operations, a chart with point logic and the unique uniform unit there. It includes the formal response at 3/2. It uses natural numbers for paths and recording depths and a Boolean sign. No physical length, thermodynamic freeze or unique cosmological history is claimed.

## A concrete obstruction to dropping the product test

For the [skew scalar interface](ReturnTransverseLabField.lean) consider the whole affine plane with

\[
 Q(x,y)\quad\Longleftrightarrow\quad x_1 y_1^*+x_2 y_2^*=-1.
\]

[Every plane in this class](ReturnTransverseLabGeometry.lean#L148) passes the base with reference \((1,0)\), origin \((0,0)\) and shift \((x_1,x_2)\mapsto(x_1+1,x_2)\). There are no stationary labels, so the stationary clause is vacuous. A distinguishing pair is available. [Every paired action](ReturnTransverseLabConverse.lean#L23) acts on its first component by one nonzero left scalar. This yields an [exact criterion](HamiltonTrial.lean#L44) within this class,

\[
 \operatorname{pmx\_datum}(Q)\quad\Longleftrightarrow\quad
    \forall a,b,\ ab=ba .
\]

This class is used to compare models. It is absent from the dependency graph of the recovery theorem. The argument uses no exhaustive list of geometric families.

[Hamilton quaternions](HamiltonCore.lean) over the earlier constructed square-root line give a concrete noncommutative example. Lean checks the [division and normalization laws](HamiltonNorm.lean), [square roots](HamiltonRoots.lean#L48) and the [actual instance](HamiltonDivision.lean#L49). No field premise remains in [the counterexample](HamiltonInternal.lean#L41). Two [explicit skew-adjoint unit quarter-turns](HamiltonTrial.lean#L50) satisfy the individual tests. The two orders in the trial give first coordinates \(j i j^*\) and \(i\). A common positive contact would imply \(ji=ij\), which fails. [Changing the marks](ReturnTransverseLabObstruction.lean#L38) cannot rescue this table.

There are two precise growth statements.

* [From any starting point](HamiltonExpansion.lean#L40), the orbit history gains one new row class at every step and retains the old entries. Each positive time from the origin has a radial probe seen only at that time.
* [Finite induced tables](HamiltonTables.lean#L41) use two disjoint sequences \(x_n=(n,0)\) and \(y_n=((- (n+1)^{-1})^*,1)\). At stage \(n\) include both sequences through index \(n\). The new point \(x_{n+1}\) meets the old point \(y_n\), and \(Q(x_j,y_n)\) holds exactly when \(j=n+1\). Each stage adds exactly two labels. Every comparison on the old labels stays unchanged. The statement uses a fixed ambient table and an increasing sequence of restrictions. It does not require each finite table to pass the whole datum independently or to be the image of the previous finite table under the displacement.

Consequently the pre-cycle conditions together with these forms of growth do not imply the product clause. A stronger physical or dynamical interpretation of reproduction would require its own precise condition and proof.

## Existence, recording and foundations

The [existence theorem](ReturnParallelTower.lean#L106) has no mathematical hypotheses. It uses the earlier constructed field as a witness. The [recovery theorem](ReturnParallelTower.lean#L39) never invokes this model. The [membership theorem](ReturnParallelTower.lean#L96) identifies recording a proposition on all solutions with proving it under the datum. Recording it on some solution is equivalent to the datum together with that proposition. The two fold depths are independent. The checker applies the recording rule to the complete theorem types, retaining every binder and premise.

The replay starts with an empty Lean kernel environment at trust level zero. It checks dependency closures, reconstructs inductive families, compares the submitted declarations including proof bodies, rejects a deliberately invalid proof and checks a recording on both faces for every submitted theorem. The checker excludes axioms, sorryAx, unsafe and partial declarations, quotient primitives, Mathlib, Drk and [excluded modules](forbidden.txt) from the relevant proof graphs. Elaboration uses Lean 4.29.1, prebuilt predecessor objects and proof-producing metaprograms. The terms remain subject to Lean's type theory and kernel rules. A successful replay gives no derivation of those metatheoretic rules from the incidence table.

The [historical comparison](signature-check.tsv) retains 2,435 open names out of 7,343. It compares printed types as a screening step. It gives no credit for a related theorem with a different statement. Absence of a printed match supplies no impossibility proof.

## Verification

The [combined log](replay.log) covers 11,186 submitted declarations, 106 additional recursors and 8,623 theorem proofs with paired recordings. All 8,401 prior theorem names are present. The 222 additional proofs comprise 202 named theorems, 19 projections of the skew scalar interface and one elaborator-generated proof. There are 31 other new named declarations, including definitions, a structure, a class and an instance. The 37 local source files comprise 33 new files and four copied supplementary sources. Counts for individual [scopes](scopes.md) overlap.

The [machine-readable graph](audit.json.gz) contains rows of name, module, kind, printed type and direct dependencies, with the exact scope lists and recording inventory. [The generated checker](replay-input.txt) imports the local modules after compilation. [The predecessor input](prior/projection-input.txt) supplies the already reviewed kernel-replay routine. The historical ledger is never used as a proof.

For an offline consistency check of the saved evidence run `python3 -B check.py`. To recompile all local Lean sources in an isolated temporary directory and replay, use the predecessor object paths in `lean_path.txt` and run

```sh
ulimit -s 65520
python3 -B replay.py
python3 -B check.py
```

For previously built local objects, `python3 -B replay.py --built` repeats only the replay. The archive includes sources and offline evidence. A live build also needs the indicated Lean installation and upstream objects.
