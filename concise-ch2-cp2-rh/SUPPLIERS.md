# Which steps the datum already supplies

[The joint audit theorem](audit/DatumSuppliers.lean#L181) takes the contact datum as its only proposition input. It reuses the existing recovery, arithmetic, geometry and finite spectral results. Its eight proofs introduce no new definitions. The theorem distinguishes a symmetry of the whole table, a scalar operation acting on its columns, and an actual response to a particular parameter.

## Start at the proposed conclusion

For a nonreal parameter \(s\), the [Casimir test](RHCasimir.lean#L74) already says
\[
 c=4s(s-1),\qquad c^*=c\quad\Longleftrightarrow\quad s+s^*=1 .
\]
Asking for reality of this scalar on precisely the zeta zeros would restate the target. The useful question is which **operation on the same response** evaluates to that scalar.

| Needed step | Existing result used | What the audit supplies |
|---|---|---|
| Recover a self-adjoint operation | [Frame laws](RHFrameReturn.lean#L60) and [raw cells](RHKernelBound.lean#L37) | The frame gives \(J^*=-J\) and \((iJ)^*=iJ\). Each finite matrix read from the compact table, or the partner on its ball, has [Hermitian entries](audit/DatumSuppliers.lean#L27). Both slots must index the same points. |
| A positive reading on a nonzero finite response | [Finite norm](RHIndexPair.lean#L79) and [adjoint action](RHHermitianAction.lean#L58) | For the row action \(v=Nu\), the audit [derives](audit/DatumSuppliers.lean#L59) \(d=\langle u,u\rangle>0\) and \(t=\langle v,u\rangle=t^*\). |
| Read a parameter from that response | [Casimir test](RHCasimir.lean#L74) and [finite eigenvalue proof](RHHermitianAction.lean#L84) | If the actual diagonal satisfies \(t=cd\) or \(t=-cd\), then \(s+s^*=1\). The diagonal equalities suffice without an entire intertwining map. A verified eigenvector equation also suffices. |
| Produce a nonzero response at each zeta zero | Historical Mathlib result described below | A normalized formal power series exists. Its differential operator and the finite matrix on the recovered table have different domains. The audit does not transfer vectors between them. |

Here \(\langle u,v\rangle\) is linear in the first variable. The sign alternatives permit either operator convention. No claim is made that either raw matrix realizes the analytic Casimir. Even self-adjoint operators can have entirely different spectra. For instance \((iJ)^2=I\) restricts the eigenvalues of that involution to square one.

### What was already proved about an analytic zero

Two older Mathlib sources were inspected separately. Neither enters the dependency graph of the new proof.

* In the parent project, `papers/riemann-hypothesis/root-packet-proof/lean/RootPacket.lean`, lines 70–107, constructs a nonzero formal kernel response with constant coefficient one and Casimir eigenvalue \(4\rho(\rho-1)\) at every nontrivial zeta zero. It also excludes real nontrivial zeros. Lines 207–218 obtain the diagonal from a differentiable isometric orbit when the orbit is identified with the arithmetic character. Lines 286–338 state the response compatibility still required in the other versions.
* In `v2/output/lamzouri-remainder/window-evidence/RamificationMultiplier.lean`, lines 127–176, a residue has form \(-k(2-2^\rho)A(\rho)\) for a continuous multiplier nonzero at the zero. Taking the ratio to the result for \(A=1\) cancels the same order and prefactor. Choosing \(A_n(s)=(1-n^{-s})(1-n^{s-1})\) gives \(-n A_n(\rho)=n^\rho+n^{1-\rho}-(n+1)\). Both factors are nonzero in the open strip. This calculation multiplies the residue probe. It does not delete a factor inside a logarithmic derivative.

The arithmetic germ equation acts on an infinite series. Truncating it requires an endpoint check. On the internal side the [prefix proof](audit/DatumSuppliers.lean#L137) constructs one nonreal parameter with every finite prefix, no vanishing endpoint and a nonreal Casimir. In contrast the [existing endpoint certificate](RHEndpoint.lean#L22) needs only an actual boundary zero. The prefix example makes no assertion about analytic zeros.

## Follow the same unit through a deletion

Write \(A\ne0\) for the reference coefficient, \(B\) for a deletion, \(U(A-B)=A,\ UV=n,\ pp^*=n\ne0\). The [deletion graph](RHDeletion.lean#L22) acts by \(m\) satisfying \(m A=p(A-B)\), so \(mU=p\). The new [proof](audit/DatumSuppliers.lean#L151) extracts the commutation part of centrality directly from linearity of every table action, in both directions. It needs no unit law for \(m\). The rest is exactly
\[
 \text{the deletion acts on }K
 \iff\text{the deletion acts on }L
 \iff V=U^*
 \iff UU^*=n.
\]
This uses the [earlier deletion theorem](RHDeletionNorm.lean#L55) and [cancellation](audit/DatumSuppliers.lean#L90). For \(U=n^\rho\), the last equality reads \(n^{\rho+\bar\rho}=n\). No angles or numerical tests enter the equivalence.

The [joint calculation at 2, 5 and 10](RHContactLaws.lean#L21) includes composition and transport on both faces. The [reflected coefficient](RHContactFixed.lean#L22) supplies a partner for the second slot. For scalar multipliers this allows \(m\overline{m'}=1\). Using the **same** multiplier in both slots requires \(m\bar m=1\). The first equality holds for \(m=2,\ m'=1/2\) as well. The second is the operative test for a deletion to be an admitted table action.

## The exact motion to the mirror

For every allowed coefficient triple \((a,b,c)\), with nonzero reference \(a\), normalize the two coordinates by \(a\) and let \(x\) be the corresponding point and \(y\) its mirror. The [orbit theorem](RHFrameOrbit.lean#L21) supplies a single action \(T\) preserving **both** tables and taking \(x\) to \(y\). The [new comparison](audit/DatumSuppliers.lean#L100) proves
\[
 K(x,x)=K(y,y),\quad L(x,x)=L(y,y),\qquad
 T(x)=x\iff x\text{ and }y\text{ occupy the same row}\iff\texttt{WeakLabel}.
\]
In particular the [two existing examples](RHDefectBound.lean#L43), \((1,1,1)\) and \((1,1,i)\), both admit that exact motion. Only the first is fixed. The [two-defect test](RHDefectBound.lean#L32) identifies the fixed case with reality of both individual defects. The [product argument](POSITIVITY.md#what-remains-for-the-two-defects) explains the simultaneous restriction for a common nonreal exponent.

**What remains open.** The old work supplies the formal response. The datum supplies self-adjointness on its own actions. To combine them requires an actual construction identifying the response at each zero with an admitted action with the correct diagonal, or an independent derivation that the actual deletion data satisfy the fixed-row test. Taking the equality as a new premise would leave the target unproved.

## Verification

Run `python3 -B audit/check_suppliers.py` from the package directory with the [same Lean setup](README.md#verification-of-both-branches) as the main audit. The separate check uses the pinned builder and the same single-worker guard. The forward closure has 4,520 declarations with no axioms, Mathlib or Lean natural numbers. With the existing writer the empty kernel replay checked 4,526 declarations, generated 31 additional recursors and verified 3,662 theorem recordings. The historical files above were read as source and were not recompiled here. The [external analytic checks](POSITIVITY.md#two-disjoint-tests-of-the-proposed-transfer) are independent of this Lean result.
