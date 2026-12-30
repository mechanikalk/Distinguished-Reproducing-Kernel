# One comparison using both faces

**The [full kernel is Hermitian](../adjoint-kernel/README.md) for every pair.** This page asks when the single entry \(C(d,d^*)\) is real. The [four-entry comparison](../adjoint-kernel/RHJoinedScalar.lean) is always self-adjoint and gives a line test without the strip or radius bounds.

Start with the [existing formal input](RHJointReturn.lean#L36). It yields two mutually dual tables, their shared arithmetic and a pairing. The following restriction uses one ordered pair. No prime, path, root order, weight or tolerance is selected.

Given any scalar \(s\), put \(d=2s-1\), \(z=d^2\) and \(m=dd^*\). Read both faces at \((d,d^*)\). The pairing there is \(z\). Denote the compact reading by \(K\) and the partner by \(L\). Use the recovered reciprocal, extended by zero at zero. Then

\[
\boxed{C=K+L^{-1}=(1+z)^3+(1-z)^3=2+6d^4.}
\]

[Lean derives the cubic cancellation](RHJointEven.lean#L21) and [reads the actual tables](RHJointSum.lean#L64). The sum is a derived observation. There is no claim that the input requires this observation to be invariant under reversal at every point.

## Both adjoints at once

Use **one** \(d\) and its adjoint. The [plane calculation](RHJointParts.lean#L53) gives self-adjoint multiplication by \(H=d+d^*\) and skew-adjoint multiplication by \(J=d-d^*\). With \(N(x)=xx^*\), put \(R=N(H)\), \(W=N(J)\). The [two identities](RHJointParts.lean#L21) give

\[
R+W=4m,\qquad z-z^*=JH,\qquad N(z-z^*)=WR .
\]

The two operators exist for every scalar. To isolate the critical line one must detect when their product vanishes.

In ordinary coordinates \(R=4(2\Re s-1)^2\), so \(R<4\) is exactly the open strip. Throughout \(R<4,\ m\ge2\), the [skew part is nonzero](RHJointLine.lean#L20) and [\(z+z^*=R-2m\) is nonzero](RHJointSum.lean#L21). In particular

\[
C-C^*=6(z+z^*)JH .
\]

The only factor that can vanish is \(H\). The [solution theorem](RHJointSolution.lean#L47) thus gives the following equivalences in this range.

\[
\boxed{C=C^*\iff z=z^*\iff H=0\iff s+s^*=1.}
\]

The [reversal theorem](RHJointLine.lean#L38) also makes these equivalent to common outputs on **both** tables at \((d,d^*)\) and \((d^*,d)\). For the unrestricted [exceptional pair](EXCEPTION.md), the two tables can agree in both orders even with distinct pairings. Its squared radius satisfies \(m^2=3\).

## When is this entry real?

[An external calculation in the strip](STRIP.md) gives \(m>15\) at any nontrivial zero, well inside the range of the theorem. It starts from the alternating series and identifies each entry through the same integral. Reversal conjugates the two readings for all inputs. To deduce the line from this test one would have to show that at a zero the particular entry \(C(d,d^*)\) equals its own conjugate. The universal Hermitian law already holds on either side of the line.

The radius cannot provide that proof by itself. For example \(d_1=1/2+(156/25)i\) and \(d_2=(313/50)i\) have the same \(m=(313/50)^2>15\). Both correspond to parameters in the strip. Only the second comparison is unchanged under reversal. Neither parameter is claimed to be a zeta zero.

## Verification

The seven Lean files add 15 theorems and one definition. `JointReadings` packages the consequences in the conclusion. The [general theorem](RHJointReturn.lean#L36) starts directly with local selection. The [closed example](RHJointReturn.lean#L61) uses the existing model and has no parameters. Both prove results before recording them. The [restart proof](RHJointReturn.lean#L19) recovers the same test from either face. Row equality suffices even when distinct names are present.

The empty-kernel replay checked 13,923 theorem statements, rejected an altered proof and rejected an altered readback type. All new declarations report empty Lean axiom lists. Of the 15 new theorems, 14 take proposition arguments. The remaining theorem constructs the closed example. The replay used cached module compilations matched to their inputs and ran the kernel driver in full.

See the [new statements and premises](../verification/joint-reflection/hypotheses.tsv), [proof dependencies](../verification/joint-reflection/routes.tsv), [scope](../verification/joint-reflection/scope.tsv) and [kernel log](../verification/joint-reflection/replay.txt). The formal comparison contains no analytic zero premise. The [external argument](STRIP.md) and [exact coordinate checks](test_joint.py) are separate from the kernel replay.

From the RH directory, check the saved evidence and the examples with

```sh
python3 -B joint-reflection/replay_joint.py --inventory
python3 -B joint-reflection/routes_joint.py --inventory
python3 -B joint-reflection/test_joint.py
```

For a fresh replay after preparing the [base](../polarization/README.md), run `python3 -B joint-reflection/replay_joint.py`. The guard permits one Lean process with a 9,536 MiB ceiling.
