# Arithmetic Nodes and Selberg

This paper workspace follows the surrounding `fpl/papers/` structure: `tex/`, `pdf/`, `claims.md`, and `lean.md`, with supporting sources, scripts, and results.

The review compares the supplied June 2026, 29-page `primes_sriram.pdf` with Selberg's original 1956 paper. The attached PDF is authoritative for this review; the neighboring live TeX source is a different revision. The scope is the critical-line theorem for the Gaussian Dedekind zeta, `zeta_Q(i) = zeta * L(chi_-4)`, not general GRH for every L-function.

**Finding:** the projected denominator arithmetic is valid, but the Section 12 proof does not close the zero theorem. The displayed forward shift does not have the claimed Euler determinant; the inverse determinant reverses zeros and poles; and the compact-dual Gram argument does not establish the required operator identification or unitarity.

**New operator construction:** the follow-up paper constructs the full Bergman-kernel family `C(s)` and proves `Tr C(s) = zeta_Q(i)(s)` for `Re(s)>1`. It also constructs a fixed self-adjoint inverse-kernel operator and proves its determinant/resolvent identity. An elementary zero-set mismatch proves that this particular determinant cannot be the completed zeta. The paper supplies exact prime-mode, torus heat-trace, and entire rank-one determinant identities, with their respective limitations.

**Remaining gap:** the review's fixed-self-adjoint identity for the *zeros* of the completed zeta is still unproved. The constructed trace and partition-function identities do not imply that correspondence or prove RH/GRH.

**Updated manuscript:** `tex/revised_article.tex` is the corrected working revision of Arithmetic Nodes. It retains the node geometry and denominator arithmetic, incorporates the constructed operators, and adds an explicit positive theta kernel, Jensen/Hermite and logarithmic-Hankel criteria, and the Gaussian explicit-formula positivity criterion. A new exact interval certificate plus an analytic tail proof establishes strict log-concavity of `Phi(sqrt(v))` for every `v>0`, and hence **every shifted degree-two Jensen inequality**. This covers infinitely many shifts, but the all-degree positivity statement remains unproved.

**Constructed adjoint factors:** the revision now gives explicit determinant-one adjoint, self-adjoint, and unitary factors for every shifted quadratic matrix. It also certifies actual adjoint factors for both 3×3 logarithmic Hankel blocks using exact theta integrals and positive LDL pivots. The pivot normalization preserves leading-block compatibility, with `A = S* S` and `det(S) = det(A) = 1`. Extending these arithmetic factors to every dimension remains unproved. The sharpened zero criterion needs either Hankel family alone, rather than both.

**Operator distinction:** a block direct sum of the quadratic factors is constructed with explicit closed domains and adjoints. Its positive part lacks compact resolvent, so it is not the zeta-zero operator required by the spectral bridge. The characteristic determinant must vary to encode zeros; its normalization is a value of one at a reference point.

**Uniform continuation investigation:** every derivative of the actual `G` is now proved strictly log-concave on the nonnegative real axis. De Bruijn's strip theorem proves both logarithmic Hankel families positive in every dimension for the modified kernel `exp(t u^2) Phi(u)` when `t >= 1/8`. The exact coefficient evolution and a sufficient backward matrix inequality are derived, but propagation to the original parameter `t=0` remains unproved. An explicit, exactly certified comparison density has the same general concavity and decay properties but a negative Hankel determinant; those properties cannot supply the missing implication.

**Diagonal route and Sigma':** the revision now proves that a nonnegative complex diagonal of the logarithmic numerator kernel implies full Gram positivity, so separate off-diagonal estimates are not necessary. For the actual Gaussian function it suffices on the unbounded region `y>0, x+y^2<=1/4`; that inequality remains unproved. The notation `Sigma'` records the user's enriched state space, retaining the full kernel states and correlations. Reproduction, diagonal first traces, determinant normalization, and characteristic divisors are distinguished explicitly.

**Full enriched reconstruction:** the kernel product identity now gives the exact unitary map `Psi -> (M Psi, Q Psi)` onto the reproduced space plus `ker(M)`, with inverse `(f,r) -> Delta f+r`, where `Delta=M*` and `Q=I-Delta M`. The compact weights `1+2=3` retain all **18 = 10 + 8** states. An exact calculation over `Q(sqrt(2),sqrt(3))` constructs both summands and verifies a complete 18-dimensional unitary coordinate matrix with determinant one. The construction includes the eight-dimensional remainder; an objection based on retaining only the rank-ten multiplication image does not apply.

**Arithmetic identification target:** for one independently specified enriched feature operator `T=J*J`, the manuscript proves that `Tr(T^m)=c_(m-1)` at every order implies `det(I+wT)=G(w)/G(0)` and the required self-adjoint resolvent identity. An equivalent target matches integrated Gram determinants to the theta coefficients `a_m/a_0`, retaining their volume-normalization factors. These implications are proved, but the all-order arithmetic matching is still unproved. The full reconstruction establishes adjointness and retention of the state space; it does not select the arithmetic dynamics by itself.

## Read

- [Corrected working revision](pdf/arithmetic_nodes_revised.pdf)
- [Editable revised manuscript](tex/revised_article.tex)
- [Revision notes and remaining proof obligations](REVISION_NOTES.md)
- [Uniform theta theorem and exact certificate](notes/uniform-theta-route.md)
- [Independent audit of the uniform certificate](notes/uniform-theta-independent-audit.md)
- [Appell recurrences and determinant-one continuation](notes/uniform-appell-route.md)
- [Uniform explicit-formula operator investigation](notes/uniform-weil-route.md)
- [Explicit adjoint factors, normalization, and operator domains](notes/adjoint-factor-construction.md)
- [Certified arithmetic factors through dimension three](notes/adjoint-factor-certificate.md)
- [Sharper one-family criterion and exact analytic kernels](notes/adjoint-kernel-route.md)
- [Full tensor remainder, unitary reconstruction, and Schur resolvent](notes/enriched-tensor-bridge.md)
- [Arithmetic moment map and explicit finite enriched vectors](notes/enriched-state-moment-map.md)
- [All-order trace and Gram-volume bridge](notes/trace-moment-bridge.md)
- [Exact compact 18 = 10 + 8 reconstruction certificate](results/compact-tensor-contraction.json)
- [Heat deformation and the remaining backward estimate](notes/uniform-deformation-investigation.md)
- [Exact new-pivot obligation](notes/uniform-pivot-investigation.md)
- [Certified counterexample to the concavity inference](notes/uniform-kernel-investigation.md)
- [Why finite data plus every quadratic shift do not suffice](notes/uniform-finite-data-obstruction.md)
- [New operator construction and proofs (10 pages)](pdf/arithmetic_node_operator_construction.pdf)
- [Editable operator-construction source](tex/operator_construction.tex)
- [Status of the constructed operators](operator-construction-claims.md)
- [Review PDF](pdf/arithmetic_nodes_selberg_review.pdf)
- [Editable mathematical source](tex/main.tex)
- [Claim-by-claim status](claims.md)
- [Formalization boundaries](lean.md)
- [Source provenance and hashes](sources/manifest.json)
- [Selberg reading map](notes/selberg-reading-map.md)

## Layout

- `tex/revised_article.tex`: corrected manuscript with separate explicit-formula, uniform-theta, closure, enriched-state bridge, and certificate includes.
- `pdf/arithmetic_nodes_revised.pdf`: compiled working revision.
- `tex/main.tex`: review, counterexamples, exact theta completion, conditional bridge theorem.
- `tex/operator_construction.tex`: full-kernel and prime-mode constructions, operator domains, proved identities, and exact obstructions.
- `pdf/arithmetic_nodes_selberg_review.pdf`: compiled review.
- `pdf/arithmetic_node_operator_construction.pdf`: compiled follow-up construction paper.
- `notes/*-operator-investigation.md` and `notes/torus-trace-investigation.md`: supporting derivations and independent audits.
- `sources/`: preserved input PDF, original Selberg proceedings, a supplemental Marklof exposition, extraction/OCR, and source manifest.
- `scripts/`: exact finite checks, theta normalization diagnostics, and the macOS OCR helper used for the scanned original.
- `results/`: reproducible check output and verification notes.
- `tmp/`: ignored rendering and local dependency cache.

The Selberg source PDF is the whole 314-page proceedings volume. The requested article occupies **PDF pages 63–103**, corresponding to **printed pages 47–87**. OCR is a reading aid; mathematical formulas must be checked against the scan.

## Reproduce

Build from `tex/` using the commands in its README. Exact checks need only Python's standard library:

```sh
python3 scripts/check_obstructions.py
python3 scripts/check_degree_two_certificate.py
python3 scripts/check_uniform_theta_concavity.py
python3 scripts/check_adjoint_factor_certificate.py
python3 scripts/check_uniform_kernel_counterexample.py
python3 scripts/check_compact_tensor_contraction.py
```

The optional theta diagnostic uses `mpmath==1.3.0` at 45-digit working precision. Install it into a project-local cache and run:

```sh
python3 -m pip install --target tmp/pythondeps -r scripts/requirements.txt
PYTHONPATH="$PWD/tmp/pythondeps" python3 scripts/check_theta_completion.py
PYTHONPATH="$PWD/tmp/pythondeps" python3 scripts/check_constructed_operators.py
PYTHONPATH="$PWD/tmp/pythondeps" python3 scripts/check_revised_moments.py
```

These computations check explicit counterexamples and normalization constants. They do not prove RH, GRH, or the required operator correspondence. No original manuscript or existing formalization was changed.
