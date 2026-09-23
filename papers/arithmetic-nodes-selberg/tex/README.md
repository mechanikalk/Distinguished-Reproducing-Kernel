# Arithmetic Nodes / Selberg TeX

Main source: `main.tex`.

Build from this directory:

```sh
pdflatex -interaction=nonstopmode -halt-on-error -jobname=arithmetic_nodes_selberg_review -output-directory=../pdf main.tex
pdflatex -interaction=nonstopmode -halt-on-error -jobname=arithmetic_nodes_selberg_review -output-directory=../pdf main.tex
```

Output: `../pdf/arithmetic_nodes_selberg_review.pdf`.

This is a separate review and conditional bridge paper. It does not replace the source Arithmetic Nodes manuscript or assert a completed critical-line proof.

The follow-up construction paper is `operator_construction.tex`. Build it with:

```sh
pdflatex -interaction=nonstopmode -halt-on-error -jobname=arithmetic_node_operator_construction -output-directory=../pdf operator_construction.tex
pdflatex -interaction=nonstopmode -halt-on-error -jobname=arithmetic_node_operator_construction -output-directory=../pdf operator_construction.tex
```

Output: `../pdf/arithmetic_node_operator_construction.pdf`. This paper proves identities for explicitly constructed operators and proves why these candidates do not establish the missing zeta-zero correspondence.

The corrected working revision of the original paper is `revised_article.tex`. Its includes cover the explicit formula, degree-two integral certificate, uniform theta theorem and certificate, determinant/adjoint closure and logarithmic moments, and references. Build it with:

```sh
pdflatex -interaction=nonstopmode -halt-on-error -jobname=arithmetic_nodes_revised -output-directory=../pdf revised_article.tex
pdflatex -interaction=nonstopmode -halt-on-error -jobname=arithmetic_nodes_revised -output-directory=../pdf revised_article.tex
```

Output: `../pdf/arithmetic_nodes_revised.pdf`. It presents proved arithmetic and analytic results and equivalent criteria for the remaining critical-line theorem. It does not label an unproved universal positivity condition as a completed proof.

The uniform theorem proves every shifted degree-two Jensen inequality using `revised_uniform_theta.tex` and `revised_uniform_theta_certificate.tex`. Reproduce its exact compact certificate from the paper root with `python3 scripts/check_uniform_theta_concavity.py`. The analytic tail and covariance proof are part of the TeX, not assumptions of the finite calculation. `revised_uniform_closure.tex` gives the fixed logarithmic-Hankel criterion and the precise determinant-one and adjoint conditions; their all-dimension arithmetic positivity remains unproved.

`revised_adjoint_factors.tex` constructs the actual quadratic and certified logarithmic-moment factors, their normalizations, paths, and appropriate operator domains. `revised_adjoint_certificate.tex` proves the integral enclosures and pivot bounds for the two 3×3 blocks. Reproduce the new certificate with `python3 scripts/check_adjoint_factor_certificate.py`. The one-family criterion in `revised_uniform_closure.tex` is now sharper; no proof for every matrix size is claimed.

`revised_heat_deformation.tex` establishes all-size positivity for the modified kernel at `t>=1/8` and states the unproved backward estimate needed for `t=0`. `revised_positive_axis.tex` proves strict derivative Laguerre inequalities on the nonnegative axis. `revised_uniform_obstruction.tex` isolates each new pivot inequality and proves why concavity and finite checks do not establish all-size positivity. Its comparison-density certificate is reproduced with `python3 scripts/check_uniform_kernel_counterexample.py`.

`revised_complex_diagonal.tex` proves that the global complex-diagonal inequality suffices for full kernel positivity, records the smaller sufficient parabolic region from the critical strip, and distinguishes the enriched state space `Sigma'` from denominator projection and determinant normalization. The complex-diagonal inequality itself is still an open obligation for this construction.

`revised_enriched_bridge.tex` proves lossless enriched reconstruction (`thm:enrichedreconstruction`) and the conditional all-order trace/Gram-volume bridge (`thm:enrichedtracebridge`). The compact reconstruction retains all `18=10+8` coordinates, including the complete multiplication kernel. Reproduce its unitary and determinant-one identities with `python3 scripts/check_compact_tensor_contraction.py` from the paper root; the exact result is `results/compact-tensor-contraction.json`. The bridge requires one independently defined positive trace-class arithmetic operator with the specified trace moments at every order. That matching condition remains unproved; the compact reconstruction alone is not asserted to establish the completed-zeta determinant.
