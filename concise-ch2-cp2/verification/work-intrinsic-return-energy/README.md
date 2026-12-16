# Exact return on finite histories

This directory extends the [contact development](../work-intrinsic-contact-recovery/README.md) and [earlier growth proof](../work-intrinsic-contact-recovery/thermal/README.md) in isolation. The question is whether keeping every old relationship while creating new ones can be imposed directly on the return operation. The answer is positive for finite observations of the existing joint computation.

## What changes in a return

Write \(K(x,y,z)\) when comparing \(x\) and \(y\) yields \(z\). The state in this test is the restriction of a table to a collection \(S\). Its successor admits the outputs as points,

\[
S^+=S\cup \{z\mid \exists x,y\in S,\ K(x,y,z)\}.
\]

This update is the least extension that retains the old points and admits all results. It is an interpretation of how observations become available. The theorem about novelty is derived. It applies to **every** nonempty finite batch, with repeated names allowed and without assuming decidable equality of arbitrary points.

* [Expands](ReleaseReturn.lean#L23) requires the new table \(L\) on \(S^+\) to agree exactly with \(K\) on the old triples in \(S\). It also requires a new diagonal entry \(K(x,x,y)\) shared by both tables, with \(x\in S\) and \(y\notin S\). The successor must again be finite.
* [finite_return](ReleaseDiagonal.lean#L118) derives this property from compact return and agreement. Write \(D(x)\) for the diagonal output. The [strict comparison](ReleaseDiagonal.lean#L30) is \(D(D(x))>D(x)\) on the recovered ray. If each \(D(D(x))\) were an old diagonal reading, the finite collection would admit an endless strict increase within itself. The proof finds a specific fresh output whose own reading is new as well.
* [recover](ReleaseReturn.lean#L38) uses the batch containing \(x,y,z\) to recover agreement on each entry. Singletons give distinct points. This is the reverse direction needed to replace global tests with finite ones.

The same table can underlie every step. An entry was unavailable at the previous stage because a point was missing. Changes to the truth of old entries would violate the test. The full carrier is already closed under the update, so strict enlargement of every infinite state would be false.

## Precisely which conditions select a return

[one_reply](ReleaseReturn.lean#L63) proves that the original whole comparison law is equivalent to the existence of **one fixed productive reply** that passes the expansion test on every nonempty finite batch. This implies agreement even for arbitrary propositions about which cells are hit or contained. The reply must come from the original joint procedure. Allowing a free choice of table would discard that constraint.

[criterion](ReleaseReturn.lean#L54) gives a version at specified marks \(e,f,o\). All four conditions below are jointly equivalent to the old compact return at the marks.

1. The saturated joint read passes the finite expansion test.
2. [ContactTest](LocalSeed.lean#L44) gives each aligned point either the exceptional nonpartner role at \(o\) or one paired probe whose unique aligned neighbor is that point.
3. [Orientation](../work-native-orbit-return/NativeOrbitReturnLift.lean) means every point can be carried to an aligned point by a correspondence that is total in both directions and preserves the paired probe observations.
4. [Interchange](../work-native-orbit-return/NativeOrbitReturnProbe.lean) means one such correspondence carries \(e\) to \(f\) and \(f\) to \(e\).

The single probe recovers the axis orbit and its separation. The derivation does not presuppose convergence of infinite readings or use a classification into four families. The contact, orientation, interchange and joint computation are substantive geometric content. Finite expansion by itself does not supply them.

[Two constructed models](ReleaseModel.lean) have both signs of the cubic comparison, a chart, point logic and expansion. The real ground model fails phase matching. The countable complex tower fails the contact convergence test. This rules out deriving those tests from this finite growth criterion alone, even with the signed companion present.

## What an energy constraint would imply

Here \(x\) is the available reserve, \(c\) is a cost and \(y\) is the reserve carried forward. Nonnegativity is represented by a norm square on the recovered axis. The [accounting rule](EnergyScale.lean#L59) requires a continuation with \(x=y+c\) for each possible fresh diagonal witness. It charges a single debit for a release. It leaves open how much energy a physical comparison would consume. All arithmetic here uses the recovered incidence operations.

* [cutoff](EnergyFlow.lean#L61) works with variable charges bounded below by any \(u>0\). If \(x/u\) is bounded by a natural mark \(m\), a path of \(m+1\) such debits is impossible. An exact integer ratio is unnecessary. A positive residual can remain at the cutoff.
* [barrier](EnergyScale.lean#L84) gives a direct link between relational growth and a proposed physical calibration. Suppose \(c\ell=\kappa>0\), and every length is at most \(b>0\). Then each debit is at least \(u=\kappa/b\). If the initial reserve \(x\) could fund every release under those restrictions, there would be a specific square-valued threshold \(d=x/u\) the comparison dynamics could not uniformly cross. The [crossing criterion](ReleaseThreshold.lean#L27) identifies crossing exactly with having a bounding mark. Under the crossing condition a permanent length ceiling is therefore impossible. This does not imply monotonicity of every individual length.
* At common density \(\tau\), the additional cell equation \(c=\tau\ell^3\) gives \(\tau\ell^4=\kappa\). [fixed_density](EnergyScale.lean#L27) proves uniqueness of length and cost from compact return and these equations, whenever such a cell exists. [fixed_stops](EnergySplit.lean#L96) excludes a continuing history under the same coverage of thresholds and accounting conditions.
* When density may vary, the [split construction](EnergySplit.lean#L58) spends half the current reserve and retains the other half. At fixed \(\kappa\), length doubles, energy decreases strictly and the density changes. [histories](EnergySplit.lean#L130) supplies a compatible growing history of every finite duration. It does not choose an infinite trajectory, and the halving rule is one possible schedule.
* [Euclid.release_energy](EnergyModel.lean) establishes the finite cutoff and the two funding alternatives on one explicit countable complex tower. The statement has no field parameter and uses no total convergence assumption.

The [thermodynamics paper](../../papers/thermodynamics/README.md) concerns evolution of densities. The [boundary load paper](../../../papers/finite-boundary-load-cosmological-rebranching/claims.md) motivates the calibration equations. A physical derivation of the debit, the initial reserve, an absolute value of \(\kappa\) or \(\tau\), a relation to entropy, and a rule for rebranching all remain open. In particular, obstruction to a further payment is weaker than complete exhaustion or a forced reset.

## Constructive scope

Compact return forces uniform crossing of each **natural mark**. On the concrete countable model, [Euclid.mark_bound](ReleaseConcrete.lean) gives a witness bounding every square value. [Euclid.all_thresholds](EnergyModel.lean) thus proves uniform crossing of every square threshold there despite failure of convergence.

Under the stronger assumption of full script return, [threshold_not_not](ReleaseThreshold.lean#L68) proves double negation of crossing at each square. This suffices for a contradiction with a perpetual bounded-length ledger. A positive uniform crossing theorem for all squares under that same assumption is [equivalent to LPO](ReleaseThreshold.lean#L73), the assertion that every Boolean stream is all false or has a true entry. [BoundSearch](BoundSearch.lean#L159) also identifies the positive bound principle with Markov's principle for Boolean streams in this setting. These are conditional equivalences. Neither search principle was assumed.

## Proofs and membership

There are 70 explicit theorems, 8 definitions and 5 generated helpers across 15 new modules. The [inventory](Declarations.md) links to every explicit declaration. The [audit](release-audit.json) includes the statements, the local transitive dependencies of each declaration, all proof terms' names and the 3,088 names used by the finite return, reflection and natural crossing results together. This last group is checked separately to exclude the concrete field models, the binary and repeated script laws and the contact convergence package.

The proof archive contains 13,549 declarations, including 9,699 theorems and 249 recursors generated during reconstruction. The source check rejects dependencies owned by the [37 excluded historical modules](forbidden.txt), including the four-family selection route. This exclusion is about actual proof dependencies. The source environment also loads earlier modules. All new theorem axiom lists are empty. Neither replay starts with Mathlib, an axiom of set theory, quotient primitives or the three standard Lean axioms. Lean's type theory and kernel remain the trusted foundation.

For each of the 9,699 theorems, the detached checker constructs and checks three additional proof terms. They record membership on the earlier constructed table, on the countable complex table, and [on every table that passes whole comparison](ReleaseReturn.lean#L81). This includes the recording rules themselves.

[ReadsBit](../work-native-intrinsic-bits/NativeIntrinsicBitsMarks.lean) includes a proof of \(P\leftrightarrow\text{AtUnit}(x)\). A [verified bit](../work-native-intrinsic-bits/NativeIntrinsicBitsLogic.lean) supplies that equivalence and the unit observation, so it recovers \(P\). The recording construction starts with a proof of \(P\). When the theorem is \(A\to B\), it records that whole implication. Membership does not supply \(A\). This distinction matters for the remaining geometric tests, convergence and energy hypotheses.

### Reproducing the checks

Run `python3 -B replay.py` here for detached verification. This uses only the [checker](CheckRelease.lean), [pins](pins.json), [compressed proof terms](Release.proof.gz) and matching Lean 4.29.1 binary. Set `CONTACT_LEAN_ROOT` to the toolchain directory if needed. The checker imports Lean for its own implementation, then rebuilds the mathematical declarations with trust level zero in an empty environment. A separate negative control replaces the proof of `Release.one_reply` in memory with a term of the wrong type and requires the kernel to reject that particular declaration.

Run `python3 -B check.py` for source verification in the project. This also checks the pinned predecessor, compiles eight supporting thermal modules and the fifteen new modules in a fresh directory, verifies imports and axiom evidence, reconstructs the archive and compares it and the inventory against this copy. The detached replay follows. The earlier source packages stay read-only. The local [lean.sh](lean.sh) wrapper is for development in this checkout.
