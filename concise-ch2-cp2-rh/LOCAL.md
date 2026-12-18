# How much does exact return recover?

The [short statement at the unique-closure checkpoint](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/b67a28a699def7b90fc5af28f4a0b5c19d781e89/concise-ch2-cp2/verification/work-intrinsic-return-row-search/DATUM-IN-ENGLISH.md#L3-L12) was

> A state's relationships determine its rule of comparison. Applying that rule must return the same rule and a state that expresses it again, preserving the unit and every earlier answer.

Thus $\mathcal K(\Sigma')=\mathcal K(\Sigma)$ for the state produced by the rule. Everything turns on what the rule actually computes. The [historical Lean predicate](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/b67a28a699def7b90fc5af28f4a0b5c19d781e89/concise-ch2-cp2/verification/work-intrinsic-return-row-search/prior/ReturnSingleInput.lean#L8-L37) already asked for symmetry of contact, a shift and a compatible change of direction. Its body is unchanged in the modular checkpoint. Calling both statements “the datum” obscured the missing implication.

## Start with (4) and (5)

Take any relation $Q$. [Equation (4)](Directions.lean#L11) specifies a collection of tests $A_k$. [Equation (5)](Directions.lean#L14) gives the reading $E_k(u,v)$, meaning that $u$ and $v$ agree on those tests. Two facts follow immediately. Membership in (4) is [symmetric](RHLocalDirections.lean#L20), even for directed $Q$. [All the readings together](Directions.lean#L17) recover row agreement.

Can (5) in turn recover (4)? Here is one precise interpretation of that question. Call a reading full when agreement there implies agreement everywhere. Reconstruct each direction using only which agreements imply which others.

$$
F(x) \iff \forall u,v,\ E_x(u,v)\to\forall j,\ E_j(u,v),
\qquad
x\in\widehat A_k \iff F(x)\lor\forall u,v,\ E_k(u,v)\to E_x(u,v).
$$

This is the evaluator already used in [calibration](RHCalibrationDirection.lean#L21). Test the single equality $\widehat A_k=A_k$ at every point. Lean expresses equality of membership by an equivalence at each argument. There is no scale factor.

* [Full readings](RHLocalDirections.lean#L27) occur precisely at points belonging to every direction.
* [Two points whose readings are both partial](RHLocalDirections.lean#L38) lie in one another's direction exactly when their readings agree on every pair.
* [Two directions with partial readings](RHLocalDirections.lean#L56) coincide if they share a point with a partial reading. The proof applies the preceding result twice at the shared point.

These implications use only this equality. They require no field, mark, motion or selected geometry. The choice of evaluator still matters. In particular, equality of directional readings can leave different contact values indistinguishable.

[The nine-point calculation](RHLocalBoundary.lean#L55) checks the equality at every reference and every point on both faces. Each face also recovers the same unit and both tables under the calibration operations. The older geometric row condition fails on each face. This settles the insufficiency of those particular tests together. It leaves open what follows from applying a comparison rule to the entire state, including the relationships used to evaluate it.

## How the earlier proof closes

There are two levels of reconstruction.

**Rows.** A [single nonempty table](RHLocalInputs.lean#L22) that agrees at every entry with its reconstruction by `hs_rebuild` is equivalent to a valid face. [Representing the contacts by that table](RHLocalInputs.lean#L41) is equivalent to the old row condition. Neither the unit nor the other face has to be given. [The same pair records](RHLocalInputs.lean#L57) the row condition, the return from (5) to (4), and a rule for recording all consequences of the row condition.

**Names.** Start with the record of the shared arithmetic and geometry. [Reading the record](RHLocalInputs.lean#L80) recovers the earlier named input $D(Q)$ and records the following statement on the same two tables, where $M$ denotes verified membership.

$$
M_{K,L}\!\left(D(Q)\ \land\ \forall Z:\mathrm{Prop},\ (D(Q)\to Z)\to M_{K,L}(Z)\right).
$$

The starting record need not include $D(Q)$ or the recording rule. [A closed example](RHLocalClosure.lean#L70) constructs a relation and tables carrying this statement without any supplied proposition. The implication from $D(Q)$ to each proposed consequence still needs a proof.

**Where the geometry enters.** The old `hs_rebuild` in the pinned `Reconstruction.lean`, lines 3621–3626, explicitly checks `rw_marked`. The shared result in `Joint.lean` also requires the reconstructed tables to agree with the originals. This explains why a short fixed-point statement using that evaluator is possible. It does not explain why evaluating the original relationships alone must yield this geometry. Reducing the written input and deriving all the tests inside the evaluator are separate tasks.

## Further conditional results

* [Availability and equality](RHLocalEquality.lean#L21) are separate in the earlier reading test. [For the selected pair](RHLocalEquality.lean#L52), evaluating either face is possible and every answer has exactly the original names on both faces.
* [The local criterion](RHLocalCriterion.lean#L94) characterizes a solution with a self-contacting mark. It uses total readings, recovery of contact at the unit, a genuine four-cycle, a perpendicular transport, common contacts and consistency of the local changes. Under these hypotheses [separation reduces to a test at the unit](RHLocalRank.lean#L22). The [generation argument](RHLocalObject.lean#L83) interprets a single object as having no proper part containing the unit and closed under the specified motions and sums. That interpretation remains conditional.
* [Both faces](RHLocalKernels.lean#L56) use $a=b(1+z)^3$ in the selected solution. The compact reading fixes $b=1$. The partner changes the sign of $z$, fixes $a=1$ and uses the stated zero convention at the pole.
* For positive dimension $n$, the [full determinant of the specified response](RHLocalFourVolume.lean#L83) is $(1+z)^{n+1}$. [Agreement with the cubic action](RHLocalFourSelection.lean#L49) is equivalent to $n=2$. The [constructed field](RHLocalFourWitness.lean#L82) supplies an instance. [Four coordinates](RHLocalFourWitness.lean#L37) can carry the cubic scalar rule and the two adjoints while the determinant at the unit is $32$ instead of $8$. Identifying the full determinant with the returned comparison needs justification before using this argument for the primitive datum.

## Verification

The [inventory](verification/local/inventory.tsv) records the proposition inputs and dependencies of each new declaration. An empty axiom list is compatible with a theorem of the form $H\to P$. The [audit](audit/check_local.py) checks the inputs independently of the kernel replay and isolates the proofs about (4) and (5) from the marked geometry.

Run `python3 -B audit/check_local.py --inventory` for the saved results or `python3 -B audit/check_local.py` for the serial guarded replay.
