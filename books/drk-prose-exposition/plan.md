# DRK Prose Book Plan

Working title:

**The Distinguished Reproducing Kernel: A Prose Guide To Exact Closure And Its Physics**

Working folder:

```text
books/drk-prose-exposition/
```

## Purpose

This is the FPL-owned plan for a prose-heavy DRK exposition. The book should explain the theory in
the method of Einstein's *Relativity: The Special and General Theory*: ordinary questions first,
short cumulative chapters, thought experiments before notation, and formulas introduced only when
the reader already feels why the formula is needed.

The formal papers remain proof-first and intentionally sparse. This book has a different job: it
should make the formal order intelligible without weakening it. Each major chapter must separate:

- proved mathematical structure;
- theorem targets and formalization interfaces;
- physical correspondence postulates;
- speculative conjectures;
- analogies used only for explanation.

## Canonical Source Base

This project now works from the FPL repo paper corpus, not from the smaller extension workspace.

Primary inventory:

```text
books/drk-prose-exposition/source-notes/fpl-paper-inventory.md
```

Repo-level source manifests:

- `papers/README.md`
- `docs/reference-set.md`
- `docs/companion-papers.md`
- `docs/roadmap.md`

Every FPL paper folder has `claims.md` and `lean.md`. Those files are the first review surface for
book work. Review TeX when available, but review the PDF when TeX is absent, incomplete, or older
than the compiled source.

## Source Intake Rule

For each chapter, create a source note before drafting. The note should record:

- source paper folders;
- title, abstract, and date from TeX or PDF;
- theorem/definition/proposition spine from `claims.md`;
- key equations;
- interpretation firewalls;
- open problems and conjectures;
- what the prose chapter is allowed to say.

Do not infer content from folder names alone. PDF-primary papers must be reviewed directly.

## FPL Dependency Order For Prose

The book should follow the actual FPL dependency order:

1. Standard RKHS versus DRK exact reproduction.
2. Primitive exact closure and non-projective equality.
3. Scalar obstruction, boundary obstruction, and global Bergman rigidity.
4. Canonical `CH^2` selection.
5. Local finite evaluation and compact stabilizer `U(2)`.
6. Quantum kinematics, Born density, and exact-normalized evolution.
7. Semiclassical Hamilton-Jacobi structure and Einstein spacetime reconstruction.
8. Vacuum structure, generalized forces, and field representations.
9. Preserved quotients and effective non-unitarity.
10. Exact thermodynamics and scale structure.
11. Hawking boundary sector reduction.
12. Cosmological rebranching, Manyverse reorigin, and the `S^3` inflation gate.
13. Arithmetic branches as appendices or a later companion volume.

This replaces the earlier smaller-workspace plan, which led with measurement/Bell/quantum-computing
outlines that are not currently FPL-owned paper folders.

## Einstein-Style Writing Rules

- Begin each chapter from an ordinary question about meaning.
- Use a concrete image or thought experiment before formal notation.
- Make the reader want the equation before writing it.
- Keep chapters short enough to hold one conceptual turn.
- Repeat central distinctions when repetition improves clarity.
- Use boxes or appendices for technical derivations.
- Never let analogy do theorem work.
- Keep physical interpretation downstream of the formal object.

For DRK, the first question is:

> What does it mean for a physical description to preserve itself exactly, and what changes when a
> reduced description forgets distinctions that the exact structure still contains?

## Revised Book Architecture

### Part I: From Evaluation To Exact Reproduction

**Chapter 1: Why Evaluation Is Not Enough**

Primary sources:

- `papers/rkhs-vs-drk/`
- `papers/no-free-parameters/claims.md`

Reader question: What changes when a kernel is treated as the primary physical object rather than
as a convenience inside a pre-existing Hilbert space?

Plain-language aim: Explain ordinary RKHS evaluation first, then show why DRK asks a stricter
question: not just how functions are evaluated, but what reproduces the structure that makes
evaluation meaningful.

Minimal math spine:

```tex
T_K = K
\qquad \text{versus} \qquad
T_K = cK.
```

Main analogy: A ruler is not enough if the rule for making rulers is itself part of the physical
system.

**Chapter 2: The Closed State Is Richer Than The Kernel**

Primary source:

- `papers/no-free-parameters/`

Reader question: What does exact closure preserve?

Plain-language aim: Explain the primitive law as preservation of `K` inside a richer closed state,
not as collapse of the entire closed state into the kernel.

Minimal math spine:

```tex
T_K(\Sigma) = (K,\Sigma'),
\qquad
K \subsetneq \Sigma'.
```

Firewall: Exact closure is not a reduced measurement record and not a projective rescaling.

**Chapter 3: Realized Kernel Geometry**

Primary sources:

- `papers/no-free-parameters/`
- `papers/quantum-foundations/`
- `papers/generalized-forces/`
- `papers/effective-field-representations/`

Reader question: If the kernel is not a separate object behind geometry, what exactly exists?

Plain-language aim: State the primitive ontology directly: the kernel is the realized restricted
geometry forced by exact closure. Geometry is not imported after the kernel, and the kernel is not a
hidden substrate behind geometry. Excitations are structured modes of realized kernel geometry;
particles, mass, energy, and fields are downstream descriptions of those modes. Local and global
closure are the same universal kernel law at different scales.

Minimal math spine:

```tex
\text{primitive ontology}=\text{realized kernel geometry},
\qquad
\text{excitations}=\text{structured modes of realized kernel geometry}.
```

Local/global principle:

```tex
\text{universal kernel geometry}
\longrightarrow
\text{local-scale realizations}
\longrightarrow
\text{derived observables}.
```

Book status: Non-projective equality has been folded into Chapters 1 and 2. Keep a standalone
non-projective chapter only if later drafting shows the reader needs a slower technical bridge.

**Chapter 4: Overlap, Contrast, And Identity**

Primary sources:

- `papers/no-free-parameters/`
- `papers/quantum-foundations/`

Reader question: How does the exact object compare possible states?

Plain-language aim: Introduce overlap, contrast, and diagonal identity as the first readable
comparison structure inherited from `K`. In prose, treat overlap as the kernel asking the geometry
question independently of magnitude; magnitude, weight, and load live in the richer closed state
`\Sigma'`.

Minimal math spine:

```tex
\widehat\Phi(A,B)=\frac{K(A,B)}{\sqrt{K(A,A)K(B,B)}},
\qquad
d(A,B)=-\log|\widehat\Phi(A,B)|.
```

### Part II: Why The Geometry Is Forced

**Chapter 5: The Scalar Obstruction**

Primary source:

- `papers/scalar-obstruction-rigidity/`

Reader question: What goes wrong when the kernel is deformed?

Plain-language aim: Explain scalar-only obstruction and why nonconstant perturbations create
structure the closure law cannot absorb.

Book status: Technical core chapter with a prose body and a proof-sketch box.

**Chapter 6: Boundary Contact Residue**

Primary source:

- `papers/boundary-scalar-obstruction-rigidity/`

Reader question: Why does the boundary matter to exact closure?

Plain-language aim: Explain boundary/contact residue as the place where scalar obstruction becomes
geometrically visible.

Minimal math object: boundary scalar obstruction and contact-volume normalization.

**Chapter 7: From Boundary Rigidity To Bergman Form**

Primary source:

- `papers/global-bergman-rigidity/`

Reader question: How does local or boundary rigidity become a global geometry claim?

Plain-language aim: Present global Bergman rigidity as the bridge from obstruction control to the
global power-law kernel.

Firewall: Distinguish completed bridges from programmatic global uniqueness targets.

**Chapter 8: The Selection Of `CH^2`**

Primary source:

- `papers/no-free-parameters/`

Reader question: Why is `CH^2` not an assumption?

Plain-language aim: State the FPL theorem ladder culminating in the canonical complex hyperbolic
plane and four real dimensions.

Minimal math spine:

```tex
(\Sigma,g_*) \cong \mathbb{CH}^2.
```

### Part III: The Local Instrument

**Chapter 9: A Point Is Not Bare**

Primary source:

- `papers/u2-stabilizer-selection/`

Reader question: What is carried by a primitive finite evaluation?

Plain-language aim: Explain the evaluation point, Hermitian two-frame, unit shell, and Hopf link
structure as the local reproduction datum.

Main analogy: A physical point in DRK behaves less like a dot and more like a local instrument.

**Chapter 10: Why `U(2)` Appears**

Primary source:

- `papers/u2-stabilizer-selection/`

Reader question: What preserves the full local reproduction datum?

Plain-language aim: Derive the local compact group as the automorphism group of the full local
datum, not as a guessed gauge group.

Minimal math spine:

```tex
\operatorname{Aut}_{\mathrm{cpt}}(\mathcal D_x)\cong U(2),
\qquad
U(2)\cong (SU(2)\times U(1))/\mathbb Z_2.
```

Firewall: This exposes an `SU(2)`-`U(1)` compact package. It does not derive the full Standard
Model, coupling constants, charge assignments, `SU(3)`, generations, or electroweak breaking.

**Chapter 11: Boundary And Sectoral Residues**

Primary source:

- `papers/u2-stabilizer-selection/`

Reader question: What remains when the full local datum is restricted?

Plain-language aim: Explain boundary `U(1)` residues, geodesics, real slices, and fibers as partial
reproductions rather than competing full local symmetries.

### Part IV: Quantum Structure From The Forced Branch

**Chapter 12: Probability Without A Measurement Postulate**

Primary source:

- `papers/quantum-foundations/`

Reader question: Where does probability enter if measurement is not primitive?

Plain-language aim: Explain how normalized overlap yields a Born-density package downstream of
exact closure.

**Chapter 13: Interference As Overlap Geometry**

Primary source:

- `papers/quantum-foundations/`

Reader question: Why do amplitudes interfere?

Plain-language aim: Treat interference as a consequence of the inherited complex overlap structure,
not as a separate rule appended to probability.

**Chapter 14: Schrodinger Form From Exact-Normalized Evolution**

Primary source:

- `papers/quantum-foundations/`

Reader question: How does evolution appear on the selected branch?

Plain-language aim: Introduce the exact-normalized generator and Schrodinger-form interface.

Minimal math spine:

```tex
L_*=\Delta_{\mu_*}
```

or the paper's exact-normalized Hamiltonian form after source review.

### Part V: From Quantum Phase To Spacetime

**Chapter 15: The Semiclassical Turn**

Primary source:

- `papers/semiclassical-structure/`

Reader question: How does classical action emerge from exact-normalized quantum evolution?

Plain-language aim: Explain the phase-amplitude split and Hamilton-Jacobi sector.

Minimal math image:

```tex
\psi = a e^{iS/\hbar}.
```

**Chapter 16: Einstein Spacetime As Reconstruction**

Primary source:

- `papers/einstein-spacetime/`

Reader question: Is spacetime primitive, or reconstructed from closure-compatible data?

Plain-language aim: Present the Einstein-value metric sector, constraints, and DeWitt-type
structure as downstream reconstruction.

**Chapter 17: The Vacuum Sector**

Primary source:

- `papers/vacuum-structure/`

Reader question: What is the vacuum after the branch has already been selected?

Plain-language aim: Explain the source-free restriction, zero-vacuum baseline, residual vacuum
potential, and cosmological-constant interpretation.

**Chapter 18: A Sectoral Response Calculus for Exact Closure**

Primary source:

- `papers/generalized-forces/`

Reader question: Can force categories be read as sector-resolved closure responses?

Plain-language aim: Explain local configuration, transport, radial/modulus, and phase/connection
response directions.

Minimal vocabulary:

```text
q, u, A, Theta
```

**Chapter 19: Fields As Representations**

Primary source:

- `papers/effective-field-representations/`

Reader question: Are continuum fields primitive, or descriptions of the selected branch?

Plain-language aim: Establish the representation-versus-primitive firewall for fields, gauge
language, superspace, and minisuperspace.

### Part VI: Reduction, Information, And Thermality

**Chapter 20: Preserved Information**

Primary source:

- `papers/effective-non-unitary-dynamics/`

Reader question: What does an interaction preserve?

Plain-language aim: Introduce preserved-information maps, outgoing quotients, and sector data.

**Chapter 21: Effective Non-Unitarity Before Measurement**

Primary source:

- `papers/effective-non-unitary-dynamics/`

Reader question: Can non-unitarity appear before an apparatus reads anything?

Plain-language aim: Explain non-faithful quotient reduction as descriptive non-invertibility, not
failure of exact closure.

Minimal math spine:

```tex
\rho_1 \neq \rho_2,
\qquad
\Pi_*\rho_1 = \Pi_*\rho_2.
```

**Interlude: Resolutions Of The Standard Stories**

Primary sources:

- `papers/quantum-foundations/`
- `papers/effective-non-unitary-dynamics/`
- `papers/effective-field-representations/`
- later FPL-owned measurement/Bell material if migrated into `papers/`

Reader question: What happens to the familiar quantum paradoxes when the primitive ontology is not
a complete wavefunction on Hilbert space?

Plain-language aim: Reinterpret Copenhagen collapse, Schrodinger's cat, Everett branching,
Bohmian hidden variables, EPR/Bell, Wigner's friend, delayed choice, no-signaling, Lorentzian
causality tension, and Born weights as standard stories generated by treating a reduced local
description as the full ontology.

Master contrast:

```tex
\text{standard paradox}
=
\text{reduced local state treated as complete ontology}.
```

DRK replacement:

```tex
\text{universal realized kernel geometry}
\longrightarrow
\text{local-scale sectors}
\longrightarrow
\text{non-faithful reduced descriptions and readable records}.
```

Placement rule: Do not use this interlude to build DRK from the start. It belongs after the reader
has met normalized overlap, Born density, exact-normalized evolution, fields as representations,
and effective non-unitarity. Earlier chapters may foreshadow the master contrast, but should not
argue through Copenhagen, Everett, Bell, or Wigner before the DRK ontology is already stable.

**Chapter 22: Exact Thermodynamic Identities**

Primary source:

- `papers/thermodynamics/`

Reader question: What thermodynamics follows once `CH^2` is already forced?

Plain-language aim: Explain the one-point contrast profile, canonical exponential family,
partition function, entropy identity, and first/second-law correspondences.

Minimal math spine:

```tex
E(A)=d(A,A_*),
\qquad
p_\beta(A)\propto e^{-\beta E(A)}.
```

**Chapter 23: Saturation And The Third Law**

Primary sources:

- `papers/thermodynamics/`
- `papers/thermodynamics-across-scales/`

Reader question: Why is absolute zero a limit rather than a finite equilibrium state?

Plain-language aim: Explain saturation, exact-normalized entropy, shell-core crossover, and local
Gaussian emergence.

**Chapter 24: Horizons As Boundary Quotients**

Primary source:

- `papers/hawking-boundary-sector-reduction/`

Reader question: Is horizon information loss destruction, or non-faithfulness of an exterior
quotient?

Plain-language aim: Derive the boundary collapse radius first, then attach the physical horizon
language downstream.

Minimal math spine:

```tex
\rho_M(r)^2=\frac{2GM}{c^2r},
\qquad
r_\partial=\frac{2GM}{c^2}.
```

**Chapter 25: Hawking Radiation As Sector Weights**

Primary source:

- `papers/hawking-boundary-sector-reduction/`

Reader question: Where does thermality enter the boundary description?

Plain-language aim: Explain boundary sector weights and the thermal-form correspondence.

Minimal math spine:

```tex
p_\omega(\beta)=\frac{e^{-\beta E_\omega}}{Z_\partial(\beta)}.
```

### Part VII: Cosmological Reorigin

**Chapter 26: No Exact Zero-Response Heat Death**

Primary source:

- `papers/finite-boundary-load-cosmological-rebranching/`

Reader question: Can an exact closure branch end in total zero response?

Plain-language aim: Explain the late-time closure obstruction and why zero-response heat death is
not an admissible exact closure state.

**Chapter 27: Finite `S^3` Boundary Load**

Primary source:

- `papers/finite-boundary-load-cosmological-rebranching/`

Reader question: If a branch cannot end in zero response, what does reclosure store?

Plain-language aim: Explain saturated `S^3` contact load, branch-projection efficiency, and
radius selection.

Minimal math spine:

```tex
E_\partial(R_c)=2\pi^2\tau_KR_c^3,
\qquad
R_c=\left(\frac{M_{\mathrm{obs}}c^2}{2\pi^2\eta\tau_{\max}}\right)^{1/3}.
```

Firewall: The proton/QCD-scale contact radius is an output of the calibration, not an assumption
that ordinary matter was packed into a proton-sized ball.

**Chapter 28: Persistent Reorigin Nodes**

Primary source:

- `papers/manyverse-reorigin-covering/`

Reader question: Does recurrence happen at an expanding frontier or at a persistent origin node?

Plain-language aim: Replace edge-budding with origin-return recurrence.

**Chapter 29: Covering Rather Than Packing**

Primary source:

- `papers/manyverse-reorigin-covering/`

Reader question: What global geometry is required for reorigin?

Plain-language aim: Explain locally finite node sets, radiation/contact support, finite overlap
multiplicity, and the no-nothingness covering condition.

**Chapter 30: The `S^3`-Only Gate**

Primary source:

- `papers/inflation-s3-gate/`

Reader question: Why is a pre-radiative gate needed if external radiation support exists?

Plain-language aim: Explain inflation as closure isolation: external support contributes to
boundary/contact load without being inherited as internal photons.

**Chapter 31: Low-Mode Boundary Memory**

Primary sources:

- `papers/manyverse-reorigin-covering/`
- `papers/inflation-s3-gate/`

Reader question: Could a reorigin gate erase detailed external radiation while preserving broad
angular imprint?

Plain-language aim: Present the CMB-imprint conjecture as a conjecture, not an established
empirical result.

### Part VIII: Arithmetic Branches And Specialist Appendices

**Chapter 32: The Gaussian Arithmetic Branch**

Primary source:

- `papers/prime-equation/`

Reader question: What arithmetic structure appears on the Gaussian-rational locus?

Plain-language aim: Explain the forced Gaussian lattice, node data, Euler factors, and Dedekind
zeta interface.

Book placement: Appendix or later companion volume unless the physics exposition needs the
arithmetic branch earlier.

**Chapter 33: Theta Self-Duality And Critical-Line Claims**

Primary source:

- `papers/riemann-hypothesis/`

Reader question: How does exact closure interact with theta self-duality?

Plain-language aim: Present the analytic-number-theory branch with strict claim-status language.

Firewall: This chapter must be written with extra caution around theorem status, analytic
assumptions, and formalization gaps.

### Part IX: Claim Status And Research Program

**Chapter 34: What Is Proved**

Primary sources:

- all `claims.md`
- all `lean.md`

Reader question: Which statements are currently theorem-level?

Plain-language aim: Give the reader a map of proved structures, packaged theorem interfaces, and
formalized Lean carriers.

**Chapter 35: What Is Open**

Primary sources:

- all paper open-problem sections;
- all `claims.md`;
- `docs/roadmap.md`.

Reader question: What would count as progress?

Plain-language aim: Separate mathematical gaps, formalization gaps, physical correspondences,
experimental questions, and speculative conjectures.

## Deferred Non-FPL Outlines

The smaller workspace included separate outlines for:

- measurement and observers;
- Bell/coupled experiments;
- quantum computing limits.

These should not drive the FPL book plan until they are migrated into FPL paper folders or added as
explicit source notes. Their themes can still be mentioned through FPL-owned sources:

- measurement probability and quantum kinematics: `papers/quantum-foundations/`;
- preserved quotients and non-unitarity: `papers/effective-non-unitary-dynamics/`;
- boundary readout and thermality: `papers/hawking-boundary-sector-reduction/`.

If the user wants those topics as full prose chapters, create FPL-owned paper or note folders first.

## Chapter Card Template

Before drafting any chapter, create a card in `chapter-cards/`.

```md
# Chapter N: Title

Primary FPL sources:

Secondary FPL sources:

Reader question:

Plain-language aim:

Required upstream results:

Primary analogy:

Secondary analogy:

Minimal math spine:

Proved claims:

Theorem targets:

Physical postulates or correspondences:

Speculative conjectures:

Interpretation firewall:

Experiments or observations:

Open problems:

Closing idea:
```

## Recommended Next Step

Create the first chapter card:

```text
chapter-cards/chapter-01-why-evaluation-is-not-enough.md
```

Required first-pass sources:

1. `papers/rkhs-vs-drk/pdf/RKHS_vs_DRK.pdf`
2. `papers/rkhs-vs-drk/claims.md`
3. `papers/no-free-parameters/claims.md`
4. `papers/no-free-parameters/tex/no-free-parameters.tex`

The first chapter should not try to prove the FPL. It should make the reader understand why exact
reproduction is a stronger organizing principle than ordinary reproducing-kernel evaluation.
