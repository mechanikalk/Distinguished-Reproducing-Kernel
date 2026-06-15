# Claim And Dependency Table

Source PDF: `pdf/distinguished_reproducing_kernel.pdf`

Editable TeX source: `tex/main.tex`

This workspace contains the standalone Distinguished Reproducing Kernel
exact-closure manuscript. It isolates reproductive co-determination, the
pair-valued closure datum `T_K(Sigma) = (K, Sigma')`, admissibility over `K`,
reproduction over `K`, realized integral admissibility, normalized overlap
geometry, local potentials, and the metric identity `g_{hat Phi} = (1/2) g_K`.

| ID | Claim | Status | Depends on |
| --- | --- | --- | --- |
| DRK.1 | Pair-valued exact closure preserves `K` while producing `Sigma'`: `T_K(Sigma) = (K, Sigma')`. | source claim / Lean scaffold | `Drk.Papers.DistinguishedReproducingKernel.DRKEquation` |
| DRK.2 | Admissibility over `K` requires closure-produced status `Sigma in Dom(T_K)` and `K` as a strict substate of `Sigma`. | source claim / Lean scaffold | `admissibility_constraint`, `admissibility_follows_from_datum` |
| DRK.3 | Reproduction over `K` requires an admissible input, exact output `T_K(Sigma) = (K, Sigma')`, and admissible produced state `Sigma'`. | source claim / Lean target | `reproduction_nonprojective_follows_from_datum`; explicit `Rep_K` interface pending |
| DRK.4 | Nondegenerate closure requires `K` to be a strict substate of both `Sigma` and `Sigma'`; basis-exhausted closure `T_K(Sigma) = (K,K)` is degenerate. | source claim / Lean scaffold | `StrictSubstate` fields of `DRKEquation` |
| DRK.5 | Nonprojective exactness fixes the reproduced basis to `K`; scalar or basis drift such as `T_K = cK` is reproduction failure unless re-admitted inside the same datum. | source claim / Lean scaffold | `scalar_eq_one`, `closure_value_constraint`, `closure_constraint` |
| DRK.6 | Realized branches yield nonzero kernel states, normalized overlaps, local logarithmic potentials, and the metric identity `g_{hat Phi} = (1/2) g_K`. | source claim / analytic-geometric target | upstream complex/Kahler kernel geometry |
| DRK.7 | State and transition admissibility require whole-state closure; partial edits of closure-coupled data are not admissible closure states. | source claim / theorem target | DRK closure datum and admissibility/reproduction definitions |
