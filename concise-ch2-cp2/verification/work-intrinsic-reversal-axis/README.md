# Growth between symmetry-related states

[The operator theorem](AxisOperators.lean) supplies both the self-adjoint square roots of diagonal labels and a total skew-adjoint quarter-turn. It works on a relation satisfying ordinary return and the growth condition below. There is no input phase, conjugate incidence, script, norm-root rule, coordinate field or family classification in that proof.

## What increases

Fix the second mark \(f\). Consider motions that carry the whole ternary relation and also preserve the actual comparison labels. In Lean those are [Corresponds](../work-native-state-symmetry/NativeStateSymmetryRelation.lean#L29) and [Transport](../work-native-pencil-orbits/NativePencilOrbitData.lean#L27) on the same relation. A motion covers the whole carrier in both directions. It may relate several indistinguishable representatives.

Let \(S\) be any nonempty finite batch of targets reachable from \(f\). The growth test asks for one such motion \(M\) and two steps
\[
 f\overset{M}{\longrightarrow}x\overset{M}{\longrightarrow}y,
 \qquad y\in S,\qquad
 \forall w\in S,\quad \operatorname{row}(x)\ne\operatorname{row}(w).
\]
A row here is the full incidence row. An already represented row cannot pass through a relabeling. Inserting \(x\) retains all old targets. The motion preserves every old comparison. The test can be used again after insertion.

This is a proposed precise interpretation of growth within a symmetry orbit. It differs from the earlier process of adjoining comparison outputs. [The real example](AxisReal.lean) proves the distinction matters.

## Equivalent tests under ordinary return

* [growth_iff](AxisGrow.lean) proves that growth for all such batches is equivalent to subdividing every comparison-preserving motion into two uses of one motion. For relations, every original transition must admit this factorization. Additional representatives are allowed.
* [local_iff](AxisLocal.lean) reduces the same requirement to a test on two endpoints. Whenever one admissible motion connects them, two repetitions of another admissible motion connect them. One intermediate witness for each pair forces a single motion that works throughout the table. This formulation mentions only \(K\).
* [steps_mirrors](AxisSelect.lean) expresses the condition as a fixed point. Every comparison-reversing symmetry has to fix a row on the orbit of \(f\).
* [steps_selection](AxisSelect.lean) proves equivalence with the joint existence of fixed square roots for all represented norms and a pair of opposite orthogonal outputs. [cells_growth](AxisCells.lean) gives the equivalent symmetric-return and asymmetric-cell test on a function.

In the recovered coordinates a reversal acts on the transverse axis by \(b\mapsto b^*c\), with \(cc^*=1\). A fixed row of unit length satisfies \(b^*c=b\), equivalently \(b^2=c\). At \(c=-1\) this forces the skew phase. For nonzero \(z\), apply the condition to \(c=z/z^*\). Then \(b^*z\) is fixed by adjunction and its square is \(zz^*\). Conversely, normalize the chord \(1+c\) using a fixed root of its norm. The vanishing chord is handled by the skew phase. [AxisBase](AxisBase.lean) proves these calculations with incidence operations.

## Why a genuinely new row exists

[AxisSites](AxisSites.lean) passes from a finite batch to distinct transverse coordinates. Every unit target has two distinct halves \(b,-b\). Distinct targets cannot share a half because squaring is single-valued. If all available halves were already retained, omit one specified half and use the other at its target. This would still supply a total relation to the same finite set with distinct inputs having disjoint outputs. [Finite surjectivity](../work-native-projective-closure/NativeSeedIterationFinite.lean#L42) rules that out. [AxisBranch](AxisBranch.lean) extracts an actual missing witness constructively.

## A weaker test for the phase

[anchored_phase](AxisAnchored.lean) uses only batches containing \(f\). In fact the proof applies growth once, to \(f\) and its reachable incident partner, whose existence already follows from ordinary return. A two-step return to \(f\) would force one of the two old rows as intermediate. The new row must therefore return to the partner and its multiplier squares to \(-1\).

[anchored_iff](AxisAnchored.lean) characterizes the full script law by this anchored growth plus the limit and endpoint tests in every available orientation. The growth condition supplies an orientation, so the universal tests cannot hold vacuously. This result removes a separately supplied incident conjugate pair. It leaves the limit and coverage questions open.

## What the explicit models prove

[AxisModel](AxisModel.lean) proves that on the compact cubic field planes the unmarked test and the finite growth test are each equivalent to algebraic complexification over the fixed field. This comparison theorem takes a field with the project's existing involutive field laws. The intrinsic result above works without that model.

* On the constructed real plane, comparison-output growth, thermal persistence, radial uniqueness, symmetric return, paired generators and finite boosts all hold together. The anchored test fails at **every** set of returning marks.
* On the countable complex example the stronger growth condition holds and is recorded in every radial fixed state. Full script reproduction fails there.

The results separate the algebraic selection problem from completion. They do not prove that bare invariance forces motion growth or that an analytic CH² and CP² realization is unique.

## Verification

The 37 named theorems were checked against the prior [script development](../work-intrinsic-script-limits/README.md). The in-memory run checked the full transitive dependencies in a fresh Lean kernel at trust level zero and rejected a corrupted proof. It also checked verified-bit and first-stage records for the replayed statements. A record of a conditional statement retains its hypotheses. The operator theorem has a separate dependency check excluding the field models and script law.

The source files use Lean 4.29.1 and the predecessor module path. The source archive, if used, belongs beside the script development in the independent concise verification tree. Run `python3 -B run_memory.py` to recheck in memory without creating object files.
