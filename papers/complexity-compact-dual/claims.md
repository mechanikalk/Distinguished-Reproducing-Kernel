# Claim Table: Complexity as Geodesic Depth Off the Compact-Dual Fixed Locus

Source TeX: `tex/main.tex`
Source PDF: `pdf/main.pdf`

## Role

This paper presents computational complexity as a geometric quantity of the single compact dual
object `CH2/CP2`.  The noncompact `CH2` presentation gives search depth; the compact `CP2`
presentation gives finite certificate readout; the dual map `Pi` is the curved Fourier map of the same object.  Hardness is
distance off the compact-dual fixed locus of `rho -> i rho`, refined by whether the off-locus twist is
an abelian period admitting the finite Fourier reduction.

## Part I -- Derivations

| ID | Claim | Status |
| --- | --- | --- |
| CX.1 | Compact dual object `CH2/CP2`: `CH2` is the noncompact presentation, curvature `-1`, continuous spectrum, ball volume `~e^{2r}`; `CP2` is the compact presentation, closed, discrete, finite; `Pi` is the curved Fourier map of the same object. | derived here, with references |
| CX.2 | Conjugacy: under `Pi`, localization on the compact basis and spread on the frequency basis are conjugate. The compact-dual fixed locus is the fixed set of `rho -> i rho`. | derived here |
| CX.3 | Arithmetic instance: search on `CH2` is the factorization shift `K(s)` with `det(I-K)^-1 = zeta_Q(i)`; verify on `CP2` is the discrete self-adjoint spectrum. | derived here, with references |
| CX.4 | Primality collapse: primality of `n` is equivalent to the coprimality circulant on `Z/n` having exactly two distinct eigenvalues, using gcd rather than factorization. The finite Fourier diagonalization is the flat finite instance of `Pi`, so the primality certificate lies on the compact-dual fixed locus. | derived here |

## Part II -- Principles

| ID | Claim | Status |
| --- | --- | --- |
| CX.5 | Geometric cost: search is `CH2` geodesic depth; verify is `CP2` discrete readout; the size parameter is `CP2` certificate capacity `C`, with bit length `b = log C`. | principle |
| CX.6 | Complexity is distance off the compact-dual fixed locus. Problems in `P` have certificates on or polynomially near the fixed locus; harder problems require off-locus search depth. | principle |
| CX.7 | Classical ordering: additive DLP and primality are on-locus; factoring and finite-field DLP have an abelian twist with an Euler-product handle and yield `L[1/3]`; ECDLP has an abelian twist without that handle and yields `2^{b/2}`. | principle, closed by Part III |
| CX.8 | `Pi` is a Cartan abelian rotation, so it linearizes abelian periodic twists and not non-abelian twists. | principle |
| CX.9 | On a finite abelian period, `Pi` is exactly the quantum Fourier transform. | theorem (`thm:piqft`) |
| CX.10 | Abelian Fourier reduction: finite abelian off-locus periods are reduced by the finite Fourier transform supplied by `Pi`; the dihedral lattice obstruction is non-abelian and lies outside that abelian reduction. | principle, closed by Part III |

## Part III -- Closures

| Closure | Claim | Status |
| --- | --- | --- |
| A | `Pi` restricted to a finite abelian period is the finite Fourier transform used by Shor-type period algorithms. | closed theorem |
| B | No-handle search gives the geometry-native exponent `1/2`; the Euler-handle cover balance gives `1/3`; the NFS prefactor is the collapsed prefactor divided by the compact-dual Hessian `nabla^2 Theta(0)=3/4`, hence `(64/9)^{1/3}`. | closed |
| C | A lattice embeds as a compact-dual Gram packet; the dihedral reflection is antiunitary conjugation parity, disjoint from the unitary determinant-lock on which `Pi` lives. | closed |
| D | The conjugacy/off-locus bound is the fundamental information complexity; operation count is a calibrated projection onto a solver/platform. | closed |

## Net Status

The paper treats the dictionary as the organizing principle and closes the four proof obligations in
the manuscript body.  The result claimed is compact-dual information complexity: primality, factoring,
finite-field DLP, and ECDLP are organized by one fixed-locus discriminator, while the finite abelian
Fourier reduction is separated from the non-abelian dihedral obstruction.
