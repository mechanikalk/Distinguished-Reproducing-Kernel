# Standalone publication revision

September 11, 2026

The manuscript starts from the explicit signed kernel, named the
distinguished reproducing kernel (DRK). Its two branches are subsequently
identified with the normalized ball Bergman kernel and the affine cubic
projective section kernel. No fixed-point characterization or uniqueness
principle is assumed.
The subtitle, abstract, and introduction identify the DRK as the signed kernel of
the compact-dual pair (CH2, CP2), with the positive branch the section
kernel on the compact dual CP2.
The subtitle and the abstract's opening use "kernel of the compact-dual
pair"; the DRK name is introduced in the introduction.
The introduction's explanatory premise and framework sentences were removed;
the foundational DRK citation is attached to the initial kernel definition.

## Substantive changes

- Added an introduction identifying the contribution and its relation to
  classical Jacobi and spherical analysis.
- Defined the metric and Casimir normalization directly from the DRK.
- Included the Sturm-Liouville maximal domain and the Liouville potential.
  The paper now proves the endpoint classification, spectral bound, spectrum,
  and absence of eigenvalues instead of citing a private working manuscript.
- Preserved the boundary integral, differential intertwining, and exact
  zero-mean Hilbert-domain result, with examples of both tail behaviors.
- Made the Jacobi scale conversion and global compact radial bands explicit.
- Replaced the unpublished width-one coercivity-certificate dependency with
  an analytic high-frequency odd-test proof of a positive arithmetic norm.
- Defined the Gaussian Weil form and supplied its explicit-formula
  normalization, including endpoint, prime, and Fourier signs.
- Included the zero-free packet construction and the bounded-covariance
  criterion previously cited from a companion manuscript.
- Distinguished the two global assumptions: the Gram identity alone bounds
  the covariance; the quadratic identity supplies the cosine evolution and
  the spectral-measure obstruction.
- Stated the exclusion theorem specifically for the unchanged radial
  Casimir and its countable orthogonal sums. It does not exclude operators
  with a different arithmetic spectral realization.
- Replaced private manuscript references with public mathematical sources,
  added PDF metadata, and corrected the build documentation.
- The author line contains the author's name only. The negative branch is
  explicitly defined on CH2 in its unit-ball realization inside C2.
- Added two published DRK references: the foundational DRK manuscript
  (10.5281/zenodo.20598239) and the compact-dual invariant calculus
  (10.5281/zenodo.20808944). They are cited for background and the signed
  radial Casimir normalization; the explicit signed kernel remains the
  starting premise.

## Verification

The final manuscript is 11 pages. All 16 NumPy regression tests pass with
Python 3.12.14 and NumPy 2.3.5. The two added tests independently check the
Liouville conjugation and the first compact Jacobi bands. The mathematical
proofs were reviewed during revision; floating-point tests are supplementary.

The PDF was built with pdfLaTeX (TeX Live 2023) and latexmk 4.79. The final
LaTeX log has no unresolved citations or references, multiply defined labels,
overfull boxes, underfull boxes, or other warnings. All pages were rendered
with Poppler and visually inspected.

The release has no private TeX inputs, external figures, arithmetic datasets,
or sibling-project imports. The paper is a standalone preprint manuscript;
its arithmetic critical-line consequence remains explicitly conditional on
the unconstructed exact global Gram realization. External peer review and
a claim of exhaustive novelty verification are not supplied by this revision.
