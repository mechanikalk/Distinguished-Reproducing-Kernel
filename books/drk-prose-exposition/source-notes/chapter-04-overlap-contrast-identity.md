# Chapter 4 Source Note: Overlap, Contrast, And Identity

## Sources Reviewed

Primary:

- `papers/no-free-parameters/claims.md`
- `papers/no-free-parameters/tex/no-free-parameters.tex`
- `papers/quantum-foundations/claims.md`
- `papers/quantum-foundations/pdf/Quantum_Foundations-6.pdf`

The `quantum-foundations` PDF was sampled with the bundled Python `pypdf` package.

## Source Spine

From `no-free-parameters`:

- Once `K` is fixed, normalized overlap data are obtained by dividing `K(z,w)` by a diagonal
  normalization:

```tex
\widehat{\Phi}(z,w)=\frac{K(z,w)}{D(z,w)}.
```

- In the balanced two-sided case, the intended reader-facing form is:

```tex
\widehat\Phi(A,B)=\frac{K(A,B)}{\sqrt{K(A,A)K(B,B)}}.
```

- Diagonal normalization gives:

```tex
\widehat\Phi(z,z)=1.
```

- Exact normalized coincidence is diagonal:

```tex
\widehat\Phi(z,w)=1 \Longleftrightarrow z=w.
```

- A guardrail is present in the source: left-normalized closed-form data can be useful for model
  rewrites, but exact coincidence should be routed through a balanced/two-sided denominator.

- On a realized phase/contrast-compatible branch, the Euler defect vanishes because normalized
  overlap is identified with the phase/contrast expression.

From `quantum-foundations`:

- Quantum kinematics imports normalized overlap and contrast from the exact fixed-point law.
- The inherited contrast is:

```tex
d(A,B)=-\log|\widehat\Phi(A,B)|.
```

- Exact diagonal identity is inherited:

```tex
\widehat\Phi(A,B)=1\Longleftrightarrow A=B,
\qquad
d(A,B)=0\Longleftrightarrow A=B.
```

- Large contrast suppresses overlap:

```tex
|\widehat\Phi(A,B)|=e^{-d(A,B)},
\qquad
|\widehat\Phi(A,B)|^2=e^{-2d(A,B)}.
```

- On patches with a local logarithm:

```tex
\log\widehat\Phi(A,B)=-d(A,B)+iS(A,B)/\hbar.
```

- Phase is not introduced independently; it is the imaginary part of the logarithm of inherited
  normalized overlap.

## Allowed Chapter Claims

Chapter 4 may say:

- Comparison is the first readable operation of realized kernel geometry.
- `K(A,B)` compares two states, while `K(A,A)` and `K(B,B)` are their self-comparisons.
- Balanced overlap is a comparison ratio read from an already fixed kernel.
- This should not be presented as "normalization" in the explanatory prose. It asks the geometry or
  direction question. The magnitude/weight/load question is separate and lives in \(\Sigma'\).
- The kernel has already survived exact closure before this comparison is read.
- Exact identity is diagonal: perfect overlap coincidence occurs only for the same state.
- Contrast is the logarithmic reading of the overlap modulus.
- Phase and contrast are downstream readings of one overlap object.
- Born density, probability, and interference should be foreshadowed only; they are not the main
  chapter target.

## Guardrails

- Do not let the word "normalization" undo Chapter 1. In explanatory prose, avoid treating overlap
  as normalization. It is the kernel assessing geometry independent of magnitude; magnitude is a
  closed-state degree of freedom in \(\Sigma'\).
- Do not introduce measurement, collapse, or probability as primitives.
- Do not make phase independent of overlap.
- Do not treat the left-normalized guardrail as the intended exact-coincidence route.
- Do not claim all of quantum theory in this chapter. This chapter prepares Chapters 12-14.
