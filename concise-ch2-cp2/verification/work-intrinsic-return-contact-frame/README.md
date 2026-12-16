# Recovering the column motion from a single incidence

[Datum](ReturnFrameDatum.lean#L47) · [Local observations](ReturnFrameDatum.lean#L39) · [Fixed marks](ReturnFrameTower.lean#L39) · [Full recovery](ReturnFrameTower.lean#L105) · [All statements](frame-inventory.md) · [Dependencies](frame-scopes.md)

Lean proves

\[
 \mathrm{cf\_datum}(Q)
 \ \longleftrightarrow\ \mathrm{uc\_datum}(Q)
 \ \longleftrightarrow\ \exists e,K,\ \mathrm{rf\_solution}(Q,e,K,\mathrm{cs\_face\_other}(K)).
\]

The [reduction](ReturnFrameDatum.lean#L129) is an equivalence on the original labels. The [stronger marked statement](ReturnFrameDatum.lean#L115) preserves \(Q,e,o\) even before testing products of simultaneous symmetries. The displacement may change when changing face. The [table equation](ReturnFrameChoice.lean#L83) uses the very same \(e\).

## What is supplied

There is just one binary incidence \(Q\). The new input makes every observation directly on it. A row is the set of labels that meet a given label. Equal rows can have different names. A radial pair is equal or has no common positive neighbour. Alignment allows another name of a radial row. A bridge is a total and onto correspondence that preserves and reflects incidence.

1. Incidence is symmetric. The marks \(e,o\) and displacement \(M\) are existential. The displacement is total and onto, takes \(o\) to \(e\) and preserves and reflects agreement on probes of each live direction. For each step \(x\mapsto y\), either \(x\) meets \(e\) or \(y\) meets a probe radial to \(e\).
2. Only for steps with \(Q(x,e)\) must bridges carry the two ends of the step into alignment with \(e\). The source must have an aligned image different from \(o\). The bridges may differ.
3. A transverse point \(f\) misses every probe radial to \(e\). One bridge taking \(f\) to \(e\) passes the previous radial return trials. Each radial target other than \(o\) requires a paired motion, a walk with an isolating comparison in its layer of quiet directions, and a common positive comparison for the two product orders with this bridge.
4. For that same \(f\), there is a path \(f\mapsto u\mapsto v\) of \(M\) and a probe \(t\) radial to \(f\) with \(Q(f,t)\) and \(Q(v,t)\). There is no test on the intermediate label \(u\). This **one observation after two steps** supplies calibration on either face.
5. For every pair \(H,J\) of simultaneous line symmetries of \(Q\), the paths \(H,J,H,J\) and \(H,H,J,J\) from some common start can end at labels with a common positive neighbour. This condition is unchanged.

The input has no column motion, column adjustment, choice of sign, arithmetic, calibrated unit law, universal fixed-point exclusion or list of geometries. The letters \(D,T\) in the local observations are incidence bridges, with no role in changing the columns. The [expansion](frame-scopes.md) uses 16 project definitions, two structures with their constructors and 14 declarations for logic, including inequality. Previously it used 18 project definitions, the same two structures and 13 declarations for logic. The number of definitions counts vocabulary. It does not measure logical independence.

## What forces the change of face

* [Distinct marks](ReturnFrameMarks.lean#L83) follow from the local alignment and transverse trials together with the displacement. If the two marks coincided, the contact alternative would yield another occupied axial target. Moving the reference to it would violate the isolation test. [The empty row](ReturnFrameAlign.lean#L193) and then [all alignments](ReturnFrameAlign.lean#L209) follow. The proof of the empty row in this direction bypasses the earlier enumeration of nine rows.
* The [intermediate geometry](ReturnFrameSeed.lean#L37) gives [addition](ReturnFrameSum.lean#L166) and [negation](ReturnFrameNeg.lean#L133) on rows. The proof adapts the earlier slide and projection arguments to a weaker hypothesis. In particular it uses neither a product test nor scalar commutativity. Negation preserves incidence on both arguments. A paired action commutes with it by [linearity](ReturnFrameFlip.lean#L38).
* To see why that single test suffices, write \(C\) for the centred part of \(M\), defined on rows by \(M(x)=e+C(x)\). Translation by \(e\) preserves the transverse projection. [The common probe](ReturnFramePeriod.lean#L61) therefore fixes the row of \(f\) under \(C^2\). The square already fixes the origin. Rigidity forces it to fix every row. [The sign argument](ReturnFrameSign.lean#L94) uses the sum of the reference and its image. If that sum is live, its fixed row forces \(C\) to be the identity. If the sum is zero, \(C\) agrees with negation at the reference and hence everywhere.
* [The two possible motions](ReturnFrameChoice.lean#L38) are \(M(x)=e+x\) and \(M(x)=e-x\), interpreted up to equality of rows. In the first case there are no self-incidences. In the second \(Q(e,e)\) holds, \(M(e)=o\) and \(M^2\) fixes every row. These alternatives exclude one another. [One commuting square](ReturnFrameChoice.lean#L52) with the transverse conjugate also detects the first case.

In the second case the inferred column action is \(D(x)=-x\). Reading \(P(x,y)=Q(x,-y)\) and taking \(N(x)=M(-x)\) yields translation by \(e\). The [trial transfer](ReturnFrameTransfer.lean#L82) keeps the same bridges, paths and angular layers up to pointwise equivalence. In the first case \(D\) is the identity, \(P=Q\) and \(N=M\). [Normalization](ReturnFrameChoice.lean#L69) constructs these witnesses. The converse classifies an old column action on the adjusted incidence, then transports the observations back to \(Q\).

## The tower and the limits of closure

For every tested frame the [fixed-mark theorem](ReturnFrameTower.lean#L39) gives a fresh positive comparison within one or two steps from any point and time, absent from the previous history. This growth statement concerns the **normalized** displacement \(N\). The unadjusted reflection is periodic.

The resulting tables have agreeing quadrance and spread readings. The separated chart carries the recovered operations, two-sided inverses off zero, square roots on the reference axis, a unique uniform unit, an axial phase, point logic and the formal response at index \(3/2\). Both link relations satisfy the same new datum. [The recording theorem](ReturnFrameRecord.lean#L48) records the input, the existence of the actual marked frame and the recovery implications at arbitrary finite depths.

The [membership equivalence](ReturnFrameRecord.lean#L38) retains hypotheses. Every solution over \(Q\) records \(P\) at the specified depths exactly when \(\mathrm{cf\_datum}(Q)\to P\). Some solution over \(Q\) records \(P\) exactly when \(\mathrm{cf\_datum}(Q)\land P\). This makes the logical boundary explicit.

[A constructed model](ReturnFrameRecord.lean#L77) witnesses the input and solution without hypotheses. [One obstruction](ReturnFrameRecord.lean#L88) shows that the stronger joint completion condition can fail. [Two admitted solutions](ReturnFrameRecord.lean#L96) disagree on an interior test at twice the unit. Complete analytic CH²/CP² selection remains open. The five observations above have not been derived from bare reproduction or growth alone.

## Recording on both faces

At depth zero `fold_record K 0 P` is just `P`. Each further step uses `Range.Early K (VerifiedBit K A)` for the previous statement `A`. This asks for a verified unit reading that persists in every nonempty radial fixed state. For example, feeding the recovery theorem to the recording rule records the full implication from `cf_datum Q` to the recovered structure. Reading it back still requires a proof of `cf_datum Q` to use that implication. The constructed example supplies this proof for one relation. The recording rule takes `P` as a Lean proposition throughout. It gives no independent derivation of Lean’s inference rules.

[One witness](ReturnFrameRegister.lean#L57) serves simultaneously for every proved proposition and every pair of finite depths. The new [global equivalence](ReturnFrameRegister.lean#L46) uses that witness to rule out vacuity. For any proposition \(P\) and fixed depths \(n,m\), the following two propositions imply each other.

* \(P\).
* For all label types, incidences, references and pairs satisfying `rf_solution`, the first table records at depth \(n\) that the other records \(P\) at depth \(m\).

The [paired audit](pair-audit.lean.inc) applies the [registration theorem](ReturnFrameRegister.lean#L38) separately to **every theorem in the checked graph**, including the registration theorem itself. It checks the solution premise, the two table arguments, the independent depth binders and the exact original theorem type. The kernel checks each constructed proof. The additional declarations used for this check are kept outside the graph being counted. [All recorded types](paired-inventory.md) are grouped by use in the recovery theorem, other abstract proofs and additional checks or examples.

## Verification

The 18 source modules contain 102 theorems and three definitions. Every local axiom report is empty. Two replays start from empty Lean 4.29.1 kernel environments at trust level zero and both reject a corrupted proof.

* The [independent replay](reduction-replay.log) checks the marked and unmarked reductions. It submits 583 declarations, including 440 proofs, and generates eight recursors. Its [names](reduction-names.json) match the full replay's dependency closure for these two statements. They use no natural numbers, Booleans, scalar chart, cubic kernel or solution predicate.
* The [full replay](frame-replay.log) submits 10,566 declarations including 8,124 proofs and generates 105 recursors, for 10,671 declarations. The recovery theorem itself reaches 7,190 declarations including 5,601 proofs. The broader tower uses natural numbers and Booleans. The paired check covers all 8,124 proof types. The earlier checks on the constructed table, the countable complex model and tables satisfying `WholeComparison` are retained.

The checked graph contains no axiom declarations, quotient primitives, proof holes or four-family classification results. Concrete field models are excluded from the abstract proofs and used separately to check existence and the limits of selection. Source elaboration uses predecessor modules, including old family-search imports whose declarations are excluded by the checker. Mathlib is absent from both source imports and the proof graph. The use of Lean's type formation, inference and inductive rules remains foundational.

The separate [historical ledger](prior/coherence-history.json) retains 4,908 of 7,343 names. Its 2,435 open names comprise 2,271 historical types under review, 162 literal proposition equalities and two proof-search statements. This proof inventory covers the new checked graph and assigns no new historical credit.

For the offline check, run `python3 -B check_frame.py`. In the workspace `python3 -B check_frame.py --history` also verifies all 42 historical report hashes. To elaborate the sources and repeat both replays with the pinned toolchain and compiled predecessors on the supplied Lean path, run

```sh
ulimit -s 65520
python3 -B replay_reduction.py
python3 -B replay_frame.py
```

The archive includes the input sources, the audit code, the saved graphs, logs and offline checker. Fresh elaboration requires the workspace toolchain and predecessor objects.
