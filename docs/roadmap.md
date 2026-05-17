# No Free Parameters: Formalization Roadmap

Source PDF: `../papers/no-free-parameters/pdf/No_Free_Parameters-19.pdf`

Working TeX: `../papers/no-free-parameters/tex/no-free-parameters.tex`

Claim table: [../papers/no-free-parameters/claims.md](../papers/no-free-parameters/claims.md)

## Goal

Formalize the theorem ladder leading from the primitive reproduction law

```text
T_K(Σ) = (K, Σ') with K ⊊ Σ'
```

to the selected geometry:

```text
canonical complex hyperbolic plane CH^2
```

## Formalization Status

The Lean development now contains data-carrying theorem packages for:

1. An abstract reproduction problem.
2. Exact fixed point reproduction as preservation of `K` inside a richer
   closed state `Σ'`.
3. Projective closure failure.
4. Scalar-only obstruction.
5. Single-channel normalization.
6. Hyperbolic Bergman class selection.
7. Canonically normalized `CH^2` conclusion.

The original skeleton milestone is complete: hidden dependencies have been
made explicit as named structures, constructors, and theorem routes. Current
completion gates are the full `lake build`, the no-hole scan over `Drk`, the
claim-target resolution audit generated from the paper-local `claims.md` files,
and `git diff --check`.

## Dependency Ladder

Initial informal dependency blocks from the paper:

- Primitive law: `T_K(Σ) = (K, Σ')`, preserving `K` while the closed state
  properly extends it.
- Non-projective exactness: rule out a maintained-kernel component
  `T K = cK` for `c ≠ 1`.
- Scalar obstruction: uncancelled scalar residues imply projective closure.
- Internal absorption: scalar residue must be absorbed by selected
  normalization.
- Single channel: radial, volume, and contact normalization channels cannot
  remain independent.
- Section comparison: exact reproduction requires comparable sections.
- Normalized overlap: `Φ_hat = K / sqrt(K_AA K_BB)`.
- Contrast and phase split: `log Φ_hat = -d + iS`.
- Compatibility pressure: `∇S = J∇d`.
- Boundary/contact residue: scalar-only obstruction corresponds to contact
  volume channel.
- Rigidity: allowed deformations collapse to the hyperbolic Bergman class.
- Selection: exterior absorption plus normalization forces complex dimension
  `2` and canonical holomorphic sectional curvature `-1`.

## Maintenance Strategy

1. Keep the paper's theorem/proposition/lemma statements synchronized with
   the paper-local `claims.md`.
2. Keep each statement classified as definitional, algebraic, analytic,
   geometric, asymptotic, or normalization-specific.
3. Mirror new claims into Lean declarations under
   `../Drk/Papers/NoFreeParameters/` or the owning companion module.
4. Encode analytic or geometric dependencies as structured data packages with
   named constructors and projection theorems.
5. New theorem names should either be proved immediately or represented by
   structured data packages whose fields are used by downstream proofs.
6. Re-run the build, hole scan, claim-target audit, and diff check before
   each checkpoint commit.
