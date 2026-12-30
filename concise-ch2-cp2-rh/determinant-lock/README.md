# The shared determinant in ranks three and two

This is an application of [the existing selection theorem](../directional/RHDirectionalSelection.lean#L62). The [entry theorem](RHLockSelection.lean#L33) has the same hypotheses. It constructs the two cubic graphs and records the determinant results inside the solution. [A separate existence theorem](RHLockSelection.lean#L65) has no table or field as a premise. The ranks specify the matrix problem examined here. This calculation does not select those ranks from arbitrary matrix sizes.

## What the map forgets

Let $U$ and $V$ preserve their respective forms and have determinant one. Take a phase $z$ with $z\bar z=1$. Consider

$$
\Phi(U,V,z)=(z^2U,z^3V).
$$

Each determinant becomes $z^6$. Scaling preserves both pairings, and the [matrix product calculation](RHLockMap.lean#L39) works entry by entry. The [identity fibre](RHLockMap.lean#L74) is precisely

$$
\left\{(\bar z^2 I_3,\bar z^3 I_2,z)\mid z\bar z=1,\ z^6=1\right\}.
$$

Each phase fixes both matrices. The [multiplication law](RHLockProduct.lean#L35) multiplies those phases. For [any two preimages](RHLockRange.lean#L83) of the same pair, exactly one such phase relates them, up to the scalar equality in use.

There is a further condition on [the image](RHLockRange.lean#L62). A pair preserving both forms with shared determinant $d$ has a preimage **if and only if** there is a phase $z$ with $z^6=d$. Given such a phase, multiplication by $\bar z^2$ and $\bar z^3$ constructs the two determinant-one matrices. The argument does not assert that every such $d$ on the recovered axis has a sixth root.

## Where the scalars come from

The general calculation is conditional on [explicit scalar operations and laws](RHLockOps.lean#L10). It allows arbitrary matrices for the two forms. [On the recovered axis](RHLockAxis.lean#L60) the solution supplies the operations, the adjoint supplies conjugation, and equality means agreement of rows. [The phases in the identity fibre](RHLockBridge.lean#L24) are precisely the earlier six roots.

The axis contains [three distinct cube roots of one](RHLockThird.lean#L39). Adjoin zero to those three points. Their multiplication and conjugation give the corresponding operations of [the four-element field](RHLockFour.lean#L111). The addition on this set has characteristic two. In particular, $1+1=0$ in the finite field. The four points are **not a subfield** under ambient addition.

* [Finite addition](RHLockCarrier.lean#L28) returns the other input when one input vanishes and zero when the inputs agree. For two different nonzero inputs, it returns the third nonzero point. The three sum to zero on the original axis.
* [The field laws force this addition](RHLockUnique.lean#L54) for the given multiplication. [Changing the naming](RHLockUnique.lean#L23) can only exchange the two nontrivial cube roots by conjugation.
* [Squaring the six phases](RHLockBridge.lean#L73) gives exactly the three finite kernel parameters. [Each has two distinct lifts](RHLockBridge.lean#L104) that are negatives of one another. This compares the parameters. It gives no additive reduction map on the whole axis.

For the four-element field, every nonzero phase has sixth power one. The standard forms are [Hermitian and nondegenerate](RHLockObstruction.lean#L70). With $\omega$ a nontrivial cube root, the pair $\operatorname{diag}(\omega,1,1)$ and $\operatorname{diag}(\omega,1)$ preserves both forms and shares determinant $\omega$. [It has no preimage](RHLockObstruction.lean#L112). A separate [finite enumeration](check_four.py) checks the 3,888 source triples and 3,888 pairs with equal determinants for the standard forms. Exactly 1,296 pairs occur, with three lifts apiece.

## Scope and checks

The [comparison](../verification/determinant-lock/comparisons.tsv) covers the kernel calculation of manuscript item 279 in coordinates. Item 151 remains partial because the general quotient requires surjectivity. The [index](../verification/determinant-lock/claims.tsv) counts partial links as mappings. It does not certify equivalence to an external statement.

The [replay](../verification/determinant-lock/replay.txt) checks 16,893 declarations and 95 additional recursors in an empty kernel. It checks the recording of 13,466 theorem statements including all 13,331 from the preceding audit. The [inventory](../verification/determinant-lock/inventory.json) lists 89 new source theorems, 35 definitions and five inductive declarations, including two structures. Each has an empty axiom report. The replay rejects a corrupted selection proof. The separate [motion comparison](../checkpoint/RHMotionComparison.lean) has its own replay.

From the package root, check the stored evidence and run the independent finite calculation.

~~~sh
python3 -B determinant-lock/replay_lock.py --inventory
python3 -B determinant-lock/check_scope.py
python3 -B determinant-lock/test_evidence.py
python3 -B determinant-lock/check_four.py
~~~

For a fresh replay, first build the audited base if needed. Run these commands serially. The guard allows one Lean worker with a 9,536 MiB limit.

~~~sh
python3 -B audit/check_axisread.py
python3 -B determinant-lock/replay_lock.py
python3 -B determinant-lock/replay_lock.py --compare
~~~
