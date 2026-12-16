# Canonical compact projection optimality — frozen handoff

Canonical source `Concise/CompactProjectionOptimality.lean`, namespace `Concise.CompactProjectionOptimality`: 292 lines, 37 public declarations, 29 theorems. Direct warning-strict source compilation passed, with its only compiled output in `/private/tmp/compact-projection-lib`. Eleven exact signatures and all37 declaration axiom queries passed; only `propext`, `Classical.choice`, and `Quot.sound` occur. No Lake, umbrella, checker, documentation, or ledger edit was made.

The module preserves the checked actual compact inner-product realization and Cauchy–Schwarz proof. It now defines normalized overlap on the actual `Projectivization ℂ Homogeneous`, defines the actual projective polar line by projectivizing the kernel of the compact Hermitian functional, and proves both quantities independent of their representatives. A nonzero incident vector is constructed explicitly, so every polar projective line is nonempty.

The principal new endpoint is:

```
projective_polarLine_attained_overlap (X P : Ray) :
  ∃ Y : Ray, Y ∈ projectivePolarLine P ∧
    overlap X Y = 1 - overlap X P ∧
    ∀ Z : Ray, Z ∈ projectivePolarLine P → overlap X Z ≤ overlap X Y
```

If the actual projected vector is nonzero, its ray attains the maximum by Cauchy–Schwarz. If projection vanishes, every incident ray has overlap zero; the constructed nonempty line supplies an attaining ray. There is no hidden nonzero-projection guard and no chosen maximizing-vector hypothesis.

## Exact CDI component scope

Source ID `CDI:signed-point-line-projection-residuals:corollary:compact-distance-and-noncompact-residual-readout`, statement4189–4210/proof4212–4237.

- 4196–4202: existing `QuadranceSpread.pointLineSpread_eq_pairEta` proves the signed residual quotient on `PairDomain`. It makes no noncompact metric-distance or positivity assertion.
- 4203–4209: existing `quadrance_gram_formula`, `quadrance_add_spread`, `gramDet2_eq_det`, and the definition of `quadrance` prove the normalized projected norm. Both original self-pairings are nonzero; the retained norm may vanish.
- 4218–4219: new `projectivePolarLine_nonempty` supplies the actual nonempty polar-line domain needed for a global minimum, including the branch where the projection itself cannot represent a ray.
- 4218–4225: new `projective_polarLine_attained_overlap` proves the full projective normalized-overlap extremum. This is the precise algebraic optimization prerequisite to the FS closest-point statement, not yet that metric statement.

The whole named corollary remains open: this main module neither constructs nor assumes an FS metric/geodesic identification. Any angular metric work remains separate scratch.

## Source normalization issue

Source300–310 specifies `cos² d_+ = η_+`, consistent with4194's `sin²` point-to-line formula. The table8439–8440 instead prints compact distance readout `2 arccos sqrt η_+`. Treat this as a factor-two inconsistency or undocumented normalization change, not as an interchangeable convention. Under the doubled distance the source-shaped formula would use `sin²(d/2)`.

## Auditing boundaries

The raw field and Hilbert/module substrate remain explicit; no internal ProofMember certification is claimed. The quotient is a genuine Mathlib quotient; the polar line is a genuine Mathlib projective subspace. The five dependency-route sets in the companion JSON are source-inspected expectations, pending the root's final compiled closure audit. Original manuscript bytes are unchanged.
