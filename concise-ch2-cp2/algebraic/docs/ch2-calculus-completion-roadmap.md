# CH2 Calculus Completion Roadmap

Status: next-phase goal record.

The current manuscript gives a CH2-native algebraic calculus for the first
milestone: Hermitian projective pair data, polar spread, triple phase,
cross-ratio laws, Heisenberg/contact readouts, normalized ball-kernel
factorization, and finite Hermitian incidence source routes.

It is not yet a complete algebraic calculus for every standard object in
complex hyperbolic two-space.  This roadmap lists the outstanding or only
partially developed pieces that should be completed next.

## Goal

Complete the next phase of the CH2-native algebraic calculus by turning each
item below into:

```text
CH2-native definition
-> proposition/theorem statement
-> proof or Lean-facing target
-> manuscript integration
-> independence check against DRK/FPL application vocabulary
```

DRK/FPL may continue to motivate why an item matters, but no item below should
be defined by an application record, source packet, response sector, or
physical interpretation.

## Outstanding Items

| ID | Item | Current state | Completion target |
| --- | --- | --- | --- |
| C2.1 | Triangle and trigonometry layer | Developed in the manuscript: point-triangle constraint, denominator-free spread numerators, cyclic spread law, Pythagoras, ideal boundary triangle chain test, pole/chain triangle identities, and typed mixed-triangle descent. | Add Lean proofs for the manuscript laws and move any optional examples to the polynomial catalogue. |
| C2.2 | Chain and complex-geodesic calculus | Developed in the manuscript: polar geodesics/chains, pole-pair position discriminator, unique chain through two boundary points, projective-unitary covariance, chain-triangle identities, tangency discriminator, chain cross-ratio laws, and intrinsic chain-plane form. | Add Lean proofs for the manuscript laws; catalogue extraction is now included in C2.10. |
| C2.3 | Bisectors and spinal spheres | Developed in the manuscript: denominator-cleared bisector polynomial, projective descent, focus symmetry, kernel-equidistance form, projective-unitary covariance, spinal-sphere boundary trace, finite Heisenberg formula, and infinity condition. | Add Lean proofs beyond the Stage 8 theorem tags. |
| C2.4 | Global CR/contact atlas | Developed in the manuscript: boundary charts with omitted pole, null-line transitivity, atlas coverage and coordinate uniqueness, projective-unitary chart-overlap scalar law, contact-conformal and volume-conformal overlap laws, boundary kernel/cross-ratio/Cartan-phase atlas covariance, affine and inversion transitions, and chains as atlas CR circles. | Add Lean proofs beyond the Stage 8 theorem tags. |
| C2.5 | Isometry and covariance package | Developed in the manuscript: projective action, stratum preservation, pair/quadrance/Gram/polar-spread/triple/cross-ratio covariance, incidence and chain covariance, boundary contact covariance, and ball-kernel automorphy-factor covariance. | Add full Lean proofs beyond the raw Stage 6 algebraic preservation lemmas. |
| C2.6 | Kernel analytic extension | Developed in the manuscript: automorphy-factor covariance for \(K_\gamma\), left-normalized base and overlap covariance, phase/contrast covariance, ball-lift boundary limit, projectively normalized agreement with the Heisenberg pair kernel, and boundary readout compatibility. | Add Lean proofs beyond the Stage 9 theorem tags. |
| C2.7 | Finite Hermitian theorem presentation | Developed in the manuscript: clean finite Hermitian unital theorem over \(\mathbb F_{q^2}/\mathbb F_q\), boundary count \(q^3+1\), anisotropic pole count \(q^2(q^2-q+1)\), row count \(q+1\), column count \(q^2\), unique-chain law, and \(2-(q^3+1,q+1,1)\) unital interpretation. | Add Lean proofs beyond the Stage 9 theorem tags and connect them to the existing source route. |
| C2.8 | Field-uniform algebraic API | Developed in the manuscript and Stage 5: four-layer API, primitive scale-weight theorem, layer descent, analytic/finite specialization split, and Lean-facing API law tags. | Use the API consistently during final restructuring and expand low-level Lean proofs where needed. |
| C2.9 | Null/internal/external interaction table | Developed in the manuscript and Stage 5: reusable domain predicates, primitive routing theorem, denominator rule, boundary-primitive rule, and orthogonality readout by domain. | Use these domain predicates consistently during final restructuring and expand low-level Lean proofs where needed. |
| C2.10 | Polynomial identity catalogue | Developed in the manuscript and Stage 9: two-point and three-point Gram identities, triangle constraint, spread numerators, Pythagoras, ideal chain test, cross-ratio symmetries, chain incidence/tangency, unique-chain pole, bisector/spinal equations, kernel covariance, finite norm-fiber equations, and incidence double count. | Use the catalogue during final restructuring and expand low-level Lean proofs where needed. |
| C2.11 | Formalization expansion | Developed as a formalization ledger and Stage 9 expansion: Stages 5--9 expose checked CH2-core API structures, covariance layers, theorem-family tags, polynomial-catalogue identities, and proof-completion markers distinct from application bridge files. | Continue low-level proof completion during final manuscript restructuring. |
| C2.12 | Manuscript restructuring | First-pass restructuring plan written in `docs/kernel-finite-polynomial-targets.md` and integrated into the manuscript. | Carry out the refactor into final theorem narrative and appendices. |

## Priority Order

1. C2.12: restructure the manuscript into final theorem narrative,
   proof sketches, Lean appendix, finite-field appendix, and motivation
   appendix.

## Acceptance Criteria

The next phase is complete only when:

1. every item C2.1--C2.12 has either a theorem/proposition in the manuscript or
   an explicitly labelled reason for being out of scope;
2. every new CH2 core claim has a Lean target, a checked proof, or a clearly
   marked proof obligation;
3. `claims.md`, `docs/theorem-ladder.md`, and `tex/main.tex` agree on the
   status of every item;
4. the core Lean files still scan clean for DRK/FPL application vocabulary;
5. the PDF builds cleanly.

## Explicit Non-Scope

This roadmap still does not claim to cover all of complex hyperbolic geometry.
The following remain background or later projects unless deliberately added:

```text
classification of lattices and triangle groups
representation varieties
automorphic forms
spectral theory
global moduli of complex hyperbolic manifolds
analytic PDE applications
```
