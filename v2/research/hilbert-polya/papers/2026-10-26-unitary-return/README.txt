UNITARY RETURN AND FINITE BOUNDARY SPECTRA IN A REPRODUCING-KERNEL MODEL
Karl J. Kreder III -- October 26, 2026

Manuscript: main.tex
Compiled paper: unitary-return-finite-boundary-spectra.pdf (15 pages)

This companion paper develops the explicit inverse of the number readout,
its bijective lift to all four-component histories, finite arithmetic trace
identities, and the finite native Casimir boundary problem. The endpoint
condition supplies the positive metric and self-adjoint response Hamiltonian.
The paper also treats simple roots, positive resolvent residues, deformations,
and exact binomial/Newton coefficient compatibility.

Arithmetic readout exponents and boundary spectral parameters are kept
separate. The finite endpoint location theorem is not an identification of
those endpoints with the nontrivial Riemann zeta zeros. Appendix B separates
Lean results, analytic Hilbert-space arguments, and numerical illustrations.

BUILD
From this directory:
  latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex
The document also compiles in the Codex built-in LaTeX editor.

FIGURE REPRODUCTION
Using Python 3 with numpy and matplotlib installed:
  python3 scripts/plot_spectra.py
The script computes the finite symmetric matrices at cutoffs N=0,...,5,
checks the threshold and first two exact examples, and writes the plot
and numerical values to figures/. Figure 1 is drawn directly in LaTeX.

LEAN PROVENANCE
The research checkout is two directories above this project. The frozen
geometric baseline is commit d58174362948d287aaf5e491420a15162820ad9b.
The associated combined audit records 1,031 axiom reports across 69 check
targets, using only propext, Classical.choice, and Quot.sound. These are
reports on declarations, not a count of independent theorems.

From the research checkout root:
  python3 scripts/verify_hilbert_polya.py
  env -u LEAN_PATH -u LEAN_SRC_PATH python3 scripts/check_hilbert_polya.py --jobs 4

This manuscript did not change the Lean sources. The source-integrity check
was rerun for this delivery; the combined Lean audit was reused. Consult
verification/research-manifest.json for the exact research source hashes
and Appendix B for the theorem correspondence. source-provenance.json
records the paper and audit-file hashes at delivery.

VALIDATION
The final source compiled successfully with both latexmk/pdflatex and the
built-in document compiler. All 15 rendered pages were visually reviewed.
The final local compiler log contains no warnings, overfull/underfull boxes,
or unresolved references. Plot values illustrate the exact theorems.
