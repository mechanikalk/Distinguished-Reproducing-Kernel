# Review of the June Yang--Mills paper and the existing Lean route

26 October 2026. The attached `main (2).pdf` is byte-identical to both PDFs in
the historical `fpl/papers/yang-mills-mass-gap` directory. SHA-256:
`66e912b671a808639b70d3e427aa369f8e0a70672fe78348f3e56996f223f9fa`.
The original PDF and TeX are preserved in sources/. The proposed revision is
paper/main.tex. Original manuscripts and active Lean sources are unchanged.

## Main result of the review

The author's proposed 1/2 route already has substantial formal support:
the existing native compact-rate matrix A, its positive weighted metric,
its exact spectrum and its relationship to the radial Casimir are all
constructed in NativeRadialSymbol. The new work strengthens those existing
identities to sharp coercivity statements. It does not restart selection,
rebuild the kernel, or posit an independent energy spectrum.

The 1/2 is first a lower endpoint of A. A positive lower endpoint alone
does not imply a gap above the vacuum: a shifted continuum could still touch
zero. Here the finite matrix calculation also proves a gap 1/2 for
H=A-(1/2)I on the complement of its constant mode, with equality attained.
That second statement is the useful finite spectral starting point.

## Original claims and revision decisions

| Original locator | Finding | Revision |
| --- | --- | --- |
| Abstract; Definition 2.2 | The formula `(1+<z,w>)^-3` is not the newer positive compact cubic kernel. At points 0 and z=(1/2,0), its Gram determinant is 64/125-1=-61/125. | Use the existing compact `(1+<z,w>)^3` and noncompact `(1-<z,w>)^-3` kernels. A section metric or an inverse diagonal is not the reproducing kernel. |
| Lemma 2.3 | `Theta(r)=3 log cosh(r/2)` has second derivative 3/4, but r uses the metric whose radial coefficient is 4. The finished selection paper uses g_K with radial coefficient 3. | State the normalization: g_0=(4/3)g_K, hence D^2Theta(0)=g_K(0)=(3/4)g_0(0). The scalar differentiation is analytic here; a full metric-to-energy identity is not claimed. |
| Definition 2.1; Section 3 | Homogeneous coordinates C^3, ten cubic sections, their 100-dimensional operator space, and four radial degree-projection symbols are different carriers. | Give the carrier map and identify the exact space of every formal theorem. |
| Definition 3.1 | The determinant line is exterior^3(C^3), not a singlet subspace contained in the fundamental C^3. In a general reducible representation there can be more than one singlet. | Remove the calculated constant radial mode for the proved result; for a general Casimir use the full invariant subspace. |
| Theorem 3.4 | The step from a Hessian on geometric tangent directions to the second variation `(3/4)||T_a v||^2` in a representation fiber is not derived. Summing norms gives a Casimir form once the fiber form is established. Equivariance alone does not choose that form or its coefficient on every irreducible block. | Retain this as a specific open identification, not a new axiom. Center the revision on the already constructed rate A. |
| Lemma 4.1; Theorem 4.2 | Positivity in each irreducible row does not by itself give a uniform lower bound across infinitely many rows. The usual SU(3) highest-weight formula supplies such a bound, but its representation-theoretic realization is not in the reviewed modules. | Explain the conditional bound and avoid presenting it as a new formal result. |
| Theorem 4.2 | 9/4 is an adjoint-only threshold under the paper's `(3/4)C_2` choice. If fundamental rows are included, the global threshold from that formula is 1. The four-dimensional radial matrix has gap 3 before scaling. | Keep row-specific thresholds distinct from the native rate gap 1/2. |
| Corollary 4.3 | Boundary visibility, scalar descent and the physical meaning of masslessness are not supplied by the Casimir inequality. | Move the claim to the unresolved physical interpretation. |
| Remark 5.1; Conclusion | A finite color-carrier bound does not construct a nontrivial four-dimensional quantum Yang--Mills theory or control all vacuum excitations, including invariant states. | State the continuum target and required bridges explicitly. |

## Relation to the zeros and 1/2-line development

The reviewed Hilbert--Polya path proves much more than a formal change of
variables. For the native finite endpoint polynomials it derives positivity,
critical-line location, simplicity and return compatibility from the exact
recurrence. The arbitrary-metric energy theorem also characterizes the
nonzero critical-line region for the two-component response Hamiltonian.

Those theorems concern finite endpoint zeros or explicitly stated response
matching. They do not identify the ordinary zeta zeros with that spectrum.
Their Hamiltonian has frequencies of both signs; it is not automatically
the positive compact A used here. In fact the existing compact quadratic
rules out matching its nonzero vectors to a critical-line Casimir. The
revision reuses the compact half-shift and preserves that distinction.

## Concrete next obligations

1. Derive the physically relevant time evolution from the same full DRK
   construction, and prove its generator is A, A-(1/2)I, a specified function
   of them, or another calculated operator. The parameter and units must be
   fixed by that derivation. Quadratic stiffness, frequency, energy and mass
   squared cannot be identified by vocabulary alone.
2. Extend from the four radial symbols to the full chosen observable/state
   carrier. Calculate the SU(3) action and its Casimir there if that is the
   selected route; prove the whole zero subspace and a uniform bound.
3. Define the physical vacuum and gauge-invariant excited states. Prove the
   gap on the physical vacuum complement, including singlet excitations.
4. Construct the quantum field theory, its spacetime observables, positivity
   and locality. If using cutoffs, control the continuum and infinite-volume
   limits with a strictly positive bound that survives both limits.

The first obligation is the immediate research target. The other obligations
are not extra DRK selection premises; they describe the statements required
to turn the present finite result into the intended Yang--Mills theorem.

## Added particles paper: narrowing the Hamiltonian bridge

The second attachment is **Particles as Compact Dual Modes**, June 2026,
23 pages. Its SHA-256 is
`142811b26f6533192ea371027cc8186215fa23a1e185867201e17c75419bd4c9`.
It matches both existing particles-compact-dual PDFs byte for byte; its PDF
and TeX are now preserved in sources/ and hashed in the source manifest.

Relevant paths are Theorem 4.6 (the proposed carrier Hessian), Theorem 4.7
(a conditional coercivity criterion), Corollary 4.8 (the asserted equality
of closed response and geometric Hessian), Principles 7.7--7.8 (response jet
and Schur complement), and Section 14 (the jet as a dynamical carrier).
These specify which response must be calculated. They do not supply a
calculated intertwiner from that response to compactRate.

There already IS a constructed DRK event Hamiltonian in Lean:
`HamiltonianReturn.hamiltonian Q = (pi/2) i Q`, whose exponential is the
actual quarter return, and whose value is regenerated at the next event.
`CompactReturnSpectrum` lifts the return to the actual cubic section carrier;
its normalized signed weights are a-b, with list
`[0,1,2,3,-1,0,1,-2,-1,-3]`. The scalar radial rate A has spectrum
`[1/2,1,3/2,2]` on a different carrier. The immediate missing statement is
an identification of the particle/closed-response energy with a specified
function or representation of these existing operators, not the bare
existence of a DRK Hamiltonian.

The particles argument that preservation of a Hermitian pairing makes the
depth return self-adjoint (Lemma 7.15) needs care: preservation gives a
unitary operator; self-adjointness requires an additional calculation.
The exact quarter return Q is already a counterexample to that general
inference. Its Hermitian generator iQ is a separate, constructed object.
The normalized overlap's modulus/phase distinction must likewise be
retained when translating the response jet.

Lemma 7.17 also needs a sharper finiteness argument. A finite-dimensional
representation can contain a higher-dimensional eigenspace and its projective
family of states. A finite set of representation labels does not by itself
exclude that degeneracy. The existing ten-section Hamiltonian explicitly has
repeated eigenvalues at 0 and at both signs of 1. Any simplicity claim for
the depth-return operator therefore needs its own calculated mechanism.

The particle paper's Section 9 mass weight `m proportional to exp(Theta)`
also needs an explicit reference scale or subtraction before Section 11's
zero-depth masslessness can be read literally: exp(0)=1. This reinforces
the need to distinguish a positive baseline from an excitation gap.
These findings concern the requested Hamiltonian route; the other particle
phenomenology claims have not received a complete independent audit here.

The historical July manuscript `drk-lagrangian-generation/tex/main.tex` also
contains a kinetic Hamiltonian readout obtained after suppressing mixed
transport terms. Its color section repeats the same proposed Casimir
response identity. It is useful context, but it does not discharge the
same-carrier identification or justify dropping mixed terms in this proof.

## External definition and normalization references

- Jaffe and Witten, [Quantum Yang--Mills Theory](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf),
  Section 4: the target concerns a nontrivial quantum theory on R^4 with a
  positive spectral gap and the stated field-theory axioms. A bound for one
  finite internal sector is only a component of that target.
- J.-Y. Kim and H.-C. Kim, [PTEP 2020, 043D03](https://academic.oup.com/ptep/article/2020/4/043D03/5825415):
  the standard label formula C_2(p,q)=(p^2+q^2+pq+3p+3q)/3. It gives 4/3
  for the fundamental and 3 for the adjoint. This external formula is not
  imported as a Lean axiom in this project.

## Validation scope

New proofs and selected upstream endpoints are compiled in the separate
project and audited for axioms. The imported upstream source hashes are
checked before and after the build. This verifies the displayed theorem
dependencies, not every theorem or physical interpretation in the original
papers. See verification/result.json for executed results and paper/main.tex
for the exact mathematical revision.

The executed check passed: 47 theorem axiom reports (23 new, 24 upstream),
with only propext, Classical.choice and Quot.sound; all 133 imported-file
hashes passed. The seven-page revised PDF compiled in both the local TeX
toolchain and the desktop editor. All pages were rendered and visually
reviewed; the final TeX log has no overfull or underfull boxes.
