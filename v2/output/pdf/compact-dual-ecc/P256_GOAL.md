# P-256 private-key determination goal

**Goal:** keep working until we find usable structure in P-256 that allows practical determination of a private key. This means an explicit, reproducible method with a credible path to beating generic ECDLP cost, not merely another exact identity or a small-field analogy.

## Current exact findings

- P-256 has a rational 3-isogeny with kernel over Fp2, but its dual cycle computes [3]. It is not an order-three endomorphism and does not improve rho.
- The correct isogenous codomain has a Hesse model over Fp3, with isomorphism over Fp6. The two norms satisfy `(N_a-1)(N_b-1)=9`; the isogenous norm sum is a sixth power, while the original-curve norm sum is a 10th power.
- The chord lift satisfies `z+z^{-1}=x`, `y^2=z^3+z^{-3}+b`, and `P(z)+P(wz)+P(w^2 z)=O` for `w^3=1`.
- A closed torus factor base of 120 points in 40 blocks gave relation rank 40, leaving nullity 80. This gives closure, not target reduction.
- Bounded tests found no low-degree rational dynamics for the Hesse parameter under translation, doubling, or a two-variable group law.

## The missing link

Find a computable target-reduction mechanism: an expression for `z([k]G)` or another relation that places a target public key in the span of known multiples of `G`, or an explicitly computable endomorphism/isogeny that improves total ECDLP cost.

## Working criteria

1. Prefer exact identities that connect the scalar `k` to a computable coordinate, not static curve invariants.
2. Any proposed method must include target reduction and an operation/memory cost model.
3. Test on P-256 itself, not only small-field analogs. Small fields are for hypothesis generation.
4. A claimed improvement must beat optimized Pollard rho with negation, about `sqrt(2)*2^127` group operations, or provide a credible new relation-based scaling.
5. Distinguish bounded negative results from impossibility proofs.
