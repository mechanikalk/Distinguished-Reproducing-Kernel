# CP2 Literature Search

Date: 2026-06-14.

## Summary

There is substantial existing mathematics for the ingredients of a compact
Hermitian projective calculus on \(\mathbb{CP}^2\), but I did not find a
single source that packages them as a Wildberger-style denominator-cleared
trigonometry for positive-definite Hermitian projective two-space.

The likely contribution is therefore organizational and algebraic:

```text
standard CP2 geometry + Bargmann/triple-product invariants
+ unitary polarity + finite Hermitian unitals
-> compact Hermitian projective calculus
```

## What Already Exists

### 1. Universal projective geometry over quadratic forms

Wildberger's general universal geometry already treats affine and projective
metrical geometry over general fields with quadratic forms.  His
``Affine and projective universal geometry'' paper explicitly describes a
purely algebraic framework for Euclidean and non-Euclidean geometries over a
general field with an arbitrary quadratic form.

Relevant sources:

- Norman J. Wildberger, ``Affine and projective universal geometry,''
  arXiv:math/0612499.
- N. J. Wildberger, ``One dimensional metrical geometry,''
  arXiv:math/0701338.
- N. J. Wildberger, ``Universal Hyperbolic Geometry I: Trigonometry,''
  arXiv:0909.1377.

Gap for CP2: this is primarily symmetric-bilinear/quadratic-form geometry.
It does not appear to give a full positive-definite Hermitian
\(\mathbb{CP}^2\) calculus with triple-product phase, \(PU(3)\)-covariance,
Hermitian line polarity, and finite unitary specializations as one package.

### 2. Standard Fubini--Study geometry of \(\mathbb{CP}^n\)

The differential-geometric side is classical.  Complex projective space is a
compact Hermitian symmetric space with its Fubini--Study metric, projective
unitary symmetry, Kähler form, homogeneous coordinates, and projective-line
geodesics.  For our purposes this supplies the analytic readout:

\[
  \cos^2 d_{FS}([z],[w])
  =
  \frac{|h(z,w)|^2}{h(z,z)h(w,w)}.
\]

Gap for CP2: the standard literature usually treats this as metric/Kähler
geometry, not as a denominator-cleared algebraic trigonometry with quadrance,
polar spread, and explicit polynomial triangle identities.

### 3. Bargmann invariants / triple-product phase

The Hermitian triple product

\[
  h(z_1,z_2)h(z_2,z_3)h(z_3,z_1)
\]

already exists under the name Bargmann invariant, especially in projective
Hilbert-space and geometric-phase literature.  Chien and Waldron give a very
useful projective-unitary formulation: finite sequences of vectors are
classified up to projective unitary equivalence by suitable cyclic products
of inner products.  They define the \(m\)-products

\[
  \Delta(v_{j_1},\ldots,v_{j_m})
  =
  \langle v_{j_1},v_{j_2}\rangle
  \cdots
  \langle v_{j_m},v_{j_1}\rangle,
\]

and in particular the triple products

\[
  T_{jk\ell}
  =
  \langle v_j,v_k\rangle
  \langle v_k,v_\ell\rangle
  \langle v_\ell,v_j\rangle.
\]

Relevant sources:

- Tuan-Yow Chien and Shayne Waldron, ``A characterisation of projective
  unitary equivalence of finite frames,'' arXiv:1312.5393.
- K. S. Akhilesh, Arvind, S. Chaturvedi, K. S. Mallesh, N. Mukunda,
  ``Geometric phases for finite-dimensional systems -- the roles of Bargmann
  Invariants, Null Phase Curves and the Schwinger Majorana SU(2) framework,''
  arXiv:1908.03325.
- Lin Zhang and Bing Xie, ``A Survey of Bargmann Invariants: Geometric
  Foundations and Applications,'' arXiv:2601.01858.

Gap for CP2: these sources give invariant theory and phase geometry, but not
a CP2-specific trigonometric calculus organized around pair quadrance, line
polarity, triangle laws, cross-ratios, bisectors, and finite Hermitian
specialization.

### 4. Projective-unitary equivalence and Gram data

The projective-unitary classification of finite frames is very close to what
we need for configurations of points in \(\mathbb{CP}^2\).  The Chien--Waldron
paper states that ordinary unitary equivalence is Gram-matrix equality, while
projective unitary equivalence allows diagonal phase conjugation of the Gram
matrix.  Cyclic products remove this phase ambiguity.

This directly supports the CP2 plan:

- pair moduli are the two-cycle data;
- triple products are the first phase-sensitive cyclic data;
- higher cyclic products classify larger configurations when needed.

Gap for CP2: this is configuration invariant theory, not metrical
trigonometry.  We still need to derive compact triangle identities and
line-polarity formulas in a geometric order.

### 5. Coherent-state and reproducing-kernel geometry

Compact Kähler and geometric-quantization literature already treats coherent
states and reproducing kernels on compact symplectic/Kähler manifolds.
Kirwin gives a systematic treatment of coherent states associated with compact
integral symplectic manifolds, including reproducing kernels and
Berezin--Toeplitz quantization.

Relevant source:

- William D. Kirwin, ``Coherent States in Geometric Quantization,''
  arXiv:math/0502026.

Gap for CP2: this gives the kernel technology, but not the elementary
projective algebraic calculus.  For CP2 we can use the simple homogeneous
kernel

\[
  K_k(z,w)=h(z,w)^k
\]

and its normalized overlap as part of a compact Hermitian calculus.

### 6. Finite Hermitian unitals and unitary polarity

Finite Hermitian geometry over \(\mathbb F_{q^2}\) is well developed.  The
classical unital in \(\mathrm{PG}(2,q^2)\) consists of the absolute points of
a nondegenerate unitary polarity, and unitary polarity graphs are also studied.

Relevant sources:

- N. Durante and A. Siciliano, ``Unitals of PG(2,q^2) containing conics,''
  arXiv:1203.1766.
- Sam Mattheus and Francesco Pavese, ``Triangle-free induced subgraphs of the
  unitary polarity graph,'' arXiv:1710.09131.

Gap for CP2: finite unitals are generally studied as finite incidence
geometry.  We can present them as the finite-field specialization of the same
Hermitian polarity and norm-fiber algebra that underlies the compact complex
calculus.

## What Seems Missing

I did not find a source that develops all of the following as one standalone
calculus for \(\mathbb{CP}^2\):

- positive-definite Hermitian projective model;
- pair modulus and determinant quadrance as primary algebraic invariants;
- Fubini--Study distance as an analytic readout rather than a definition;
- triple-product phase as a compact Hermitian triangle invariant;
- denominator-cleared CP2 triangle laws;
- line-pole duality and polar spread;
- cross-ratios on projective lines and pencils;
- compact bisector polynomials and normal forms;
- homogeneous kernel overlap calculus;
- finite Hermitian/unitary-polarity specialization.

That is the opening.  The CP2 corpus should not claim these ingredients are
new individually.  The contribution should be the integrated,
denominator-cleared, field-uniform Hermitian projective calculus.

## Initial Citation Set

```bibtex
@article{wildberger-affine-projective,
  author = {Norman J. Wildberger},
  title = {Affine and projective universal geometry},
  journal = {arXiv preprint},
  eprint = {math/0612499},
  year = {2006}
}

@article{wildberger-one-dimensional,
  author = {N. J. Wildberger},
  title = {One dimensional metrical geometry},
  journal = {arXiv preprint},
  eprint = {math/0701338},
  year = {2007}
}

@article{wildberger-uhg,
  author = {N. J. Wildberger},
  title = {Universal Hyperbolic Geometry I: Trigonometry},
  journal = {arXiv preprint},
  eprint = {0909.1377},
  year = {2009}
}

@article{chien-waldron-projective-unitary,
  author = {Tuan-Yow Chien and Shayne Waldron},
  title = {A characterisation of projective unitary equivalence of finite frames},
  journal = {arXiv preprint},
  eprint = {1312.5393},
  year = {2013}
}

@article{akhilesh-bargmann,
  author = {K. S. Akhilesh and Arvind and S. Chaturvedi and K. S. Mallesh and N. Mukunda},
  title = {Geometric phases for finite-dimensional systems -- the roles of Bargmann Invariants, Null Phase Curves and the Schwinger Majorana SU(2) framework},
  journal = {arXiv preprint},
  eprint = {1908.03325},
  year = {2019}
}

@article{zhang-xie-bargmann-survey,
  author = {Lin Zhang and Bing Xie},
  title = {A Survey of Bargmann Invariants: Geometric Foundations and Applications},
  journal = {arXiv preprint},
  eprint = {2601.01858},
  year = {2026}
}

@article{kirwin-coherent-states,
  author = {William D. Kirwin},
  title = {Coherent States in Geometric Quantization},
  journal = {Journal of Geometry and Physics},
  volume = {57},
  number = {2},
  pages = {531--548},
  year = {2007},
  eprint = {math/0502026}
}

@article{durante-siciliano-unitals,
  author = {N. Durante and A. Siciliano},
  title = {Unitals of PG(2,q^2) containing conics},
  journal = {arXiv preprint},
  eprint = {1203.1766},
  year = {2012}
}

@article{mattheus-pavese-unitary-polarity-graph,
  author = {Sam Mattheus and Francesco Pavese},
  title = {Triangle-free induced subgraphs of the unitary polarity graph},
  journal = {European Journal of Combinatorics},
  year = {2018},
  eprint = {1710.09131}
}
```
