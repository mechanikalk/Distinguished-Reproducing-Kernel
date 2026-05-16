# No Free Parameters: Formalization Roadmap

Source PDF: `../source/No_Free_Parameters-19.pdf`

Working TeX: `../source/no-free-parameters.tex`

Claim table: [claims.md](claims.md)

## Goal

Formalize the theorem ladder leading from the primitive reproduction law

```text
T_K(Σ) = (K, Σ') with K ⊊ Σ'
```

to the selected geometry:

```text
canonical complex hyperbolic plane CH^2
```

## First Formal Milestone

Build a Lean skeleton that states:

1. An abstract reproduction problem.
2. Exact fixed point reproduction as preservation of `K` inside a richer
   closed state `Σ'`.
3. Projective closure failure.
4. Scalar-only obstruction.
5. Single-channel normalization.
6. Hyperbolic Bergman class selection.
7. Canonically normalized `CH^2` conclusion.

The first pass should make every hidden dependency explicit. The goal is a
clean statement graph, not a complete analytic proof.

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

## Working Strategy

1. Transcribe the paper's theorem/proposition/lemma statements into
   `claims.md`.
2. Classify each statement as definitional, algebraic, analytic, geometric,
   asymptotic, or normalization-specific.
3. Mirror the claims into Lean declarations under
   `../Drk/Papers/NoFreeParameters/`.
4. Encode definitions first, even if they are abstract.
5. State theorem stubs with exact hypotheses.
6. Replace stubs from the bottom up with proofs when mathlib has enough
   infrastructure.
