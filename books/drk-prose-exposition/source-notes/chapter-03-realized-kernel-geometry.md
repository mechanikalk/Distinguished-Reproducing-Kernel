# Chapter 3 Source Note: Realized Kernel Geometry

## Sources Reviewed

Primary:

- `papers/no-free-parameters/claims.md`
- `papers/no-free-parameters/tex/no-free-parameters.tex`

Downstream vocabulary check:

- `papers/quantum-foundations/pdf/Quantum_Foundations-6.pdf`
- `papers/generalized-forces/pdf/sectoral_response_calculus_for_exact_closure.pdf`
- `papers/effective-field-representations/pdf/Effective_Field_Representations-2.pdf`

The system `pdftotext` utility is not installed, but the bundled Python runtime has `pypdf`.
The first pages of the downstream PDFs were extracted with `pypdf` for source orientation.

## Source Spine

From `no-free-parameters`:

- The primitive law is pair-valued:

```tex
T_K(\Sigma)=(K,\Sigma'),\qquad K\subsetneq\Sigma'.
```

- The maintained kernel is preserved inside a richer closed state and does not exhaust that state.
- `\operatorname{Closure}(K)=K` is only the kernel-component projection of the full state
  transform.
- The selected geometry is the canonically normalized complex hyperbolic plane `\mathbb{CH}^2`.
- Normalized overlap is obtained from the fixed kernel:

```tex
\widehat{\Phi}(z,w)=\frac{K(z,w)}{D(z,w)}
```

with the familiar balanced form:

```tex
\widehat\Phi(A,B)=\frac{K(A,B)}{\sqrt{K(A,A)K(B,B)}}.
```

From `quantum-foundations`:

- Quantum-kinematic structures are downstream of the exact fixed-point law and normalized overlap.
- Contrast is inherited as:

```tex
d(A,B)=-\log|\widehat\Phi(A,B)|.
```

- Density, phase, and Schrodinger-form dynamics are derived or interpreted downstream, not
  primitive at the theorem level.

From `generalized-forces`:

- The closed state is written as `T_K(\Sigma)=(K,\Sigma')`.
- Local response directions live in the closed configuration state `\Sigma'`.
- The comparison structure is induced by the maintained kernel.
- The four response directions are `q`, `u`, `A`, and `\Theta`.
- Classical force laws appear only after projection into mechanical, radiative, or metric
  representations.

From `effective-field-representations`:

- The closure-selected branch is primary.
- Field, gauge, superspace, and minisuperspace descriptions are downstream coordinate
  representations, not primitive ambient ontology.

## Allowed Chapter Claims

The chapter may say:

- The primitive ontology should be read as realized kernel geometry, not as a hidden kernel behind
  geometry.
- The kernel is the realized restricted geometry forced by exact closure.
- `\Sigma'` carries more than the kernel: states, measures, configurations, response directions,
  and modes.
- The kernel geometry may be described ontologically as universal but locally realized at different
  scales: local sectors are local-scale realizations of the same exact self-reproducing structure,
  not independent regions with private rules.
- Local closure and global closure should be explained as the same kernel law at different scales.
  Local exactness therefore gives global compatibility by construction, not by an after-the-fact
  synchronization mechanism.
- Excitations are structured modes of realized kernel geometry.
- Particles, mass, energy, fields, and gauge descriptions are downstream readings or
  representations of those modes.
- The next natural question is which realized geometry can satisfy exact reproduction, leading to
  scalar obstruction, boundary rigidity, Bergman form, and `\mathbb{CH}^2`.

## Guardrails

- Do not say the kernel is a separate hidden object behind the world.
- Do not say particles, mass, energy, fields, or wavefunctions are primitive.
- Do not make the chapter prove Born density, generalized forces, or effective field
  representation theorems. Use them only as foreshadowing.
- Do not collapse `\Sigma'` into `K`; the closed state remains richer than the kernel.
- Do not say local closure mechanically causes global closure. Say the local and global are the
  same kernel law at different scales.
