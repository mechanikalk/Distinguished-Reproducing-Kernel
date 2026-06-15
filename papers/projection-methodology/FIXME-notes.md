# Projection-methodology paper — change log

Walk-through with Karl, 2026-06-09 → 2026-06-11. All items below were APPLIED to
`tex/main.tex` (compiles clean, 10pp). Checkpoint of the pre-walkthrough draft:
`tex/main.checkpoint-20260609.tex`. This file is now a record, not a to-do list.

## APPLIED

1. **Sector matrix vs. channel matrix disambiguated** (§"Channel extraction").
   - Sector matrix `H_K = (H_ab)`, 4x4 over {q,u,A,Θ} — where `H_{AΘ}` lives.
   - Channel matrix renamed `M_{K,S}`, indexed by open apertures {i,j} — where `M_{+-}` lives.
   - Added Remark giving the map: `M_ij = <e_i | A-sector coherence op from H_AA | e_j>`.
   - All downstream `H_{+-}` / `H_{K,S}` updated to `M_{+-}` / `M_{K,S}`.

2. **H_{AΘ} modulates-but-does-not-source the passive fringe** (Remark, §"Channel extraction").
   - Passive readout has only single + pair terms; H_AA sources the pair coeff (fringe),
     H_{AΘ} lands in the same M_{+-} slot as a contrast modulation, no independent fringe.
   - Orthogonal-tag check + weak-limit envelope folding. Forward-ref to coupled-boundary §.

3. **Measure anchored on saturation arithmetic, not the 2+1 story** (§"exact-normalized measure").
   - Derivation: partition integral = B(2, 3β/2 - 3), finite iff β>2, β=2 = required
     saturation; only exponent -4 lands the edge on β=2 (-3 and -5 fail). Pinned independently.
   - 2+1 channel-collapse now presented as the *interpretation*, imported from [FPL].

4. **Sorkin selection-rule ladder** (new §, replaces "Passive triple slit").
   - General S_n = inclusion-exclusion over open subsets; Prop: S_n=0 for n>k, k=max interaction
     order; k = max{n : S_n ≠ 0}; ties to which response-jet block is contracted.
   - Old S_3=0 now a Corollary (n=3, k=2 rung). Discrimination table + non-termination remark.

5. **Dial-difference grid + purity criterion** (new §"Block resolution").
   - Mixed difference Δ_{a1..am} isolates block T_{a1..am} (Möbius over dial lattice).
   - 2D grid: open-set axis (order) × dial axis (sector block). Remark connects to the two
     matrices of #1.
   - Dial purity audit: phase-plate→A, absorber→Θ PURE; L (fixed λ)→u PURE; λ IMPURE (u+A);
     translate→q pure only in weak limit (q + (∇w_K)·Θ leak = strong-field position-potential
     entanglement). Purity criterion proposition (pushforward of single-sector displacement;
     weak limit makes π locally isometric → all dials pure).
   - Summary table extended (steps 8,9); closing para reframes cross-term recovery as
     designed differences-of-projections (crystallography spirit).

## OPEN — needs Karl's call

- **Title/author attribution.** I added "Karl J. Kreder III" + a title to the originally
  anonymous/untitled draft, to match repo convention. Confirm keep, or revert to untitled.

## POSSIBLE NEXT INCREMENTS (not started)

- Compute the (∇w_K)·Θ q-leak coefficient explicitly (close the q row quantitatively).
- Test whether the ladder×grid double-difference has its own higher selection rules.
- Consider a `claims.md` for this paper (repo convention; currently none).
