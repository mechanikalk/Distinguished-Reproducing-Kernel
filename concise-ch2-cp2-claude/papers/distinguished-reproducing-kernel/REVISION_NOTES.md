# Proposed scope and changes

This proposal follows the agreed scope for the DRK paper: establish a useful
closure framework with necessary restrictions and conditional local geometry.
Existence and full identification of a realized branch belong to the Fixed
Point paper. The proposal does not depend on proving those later results.

The abstract's final sentence was subsequently updated to the author's exact
wording: "The construction and identification of an admissible solution is
left for future work."

Single-transition notation uses Sigma and Sigma-prime consistently with
the primitive closure law. Indexed states denote multi-event histories.

The abstract, introduction, analytic sections, and concluding discussion frame
positive holomorphic kernel geometry as exploration of a candidate analytic
realization. The geometric conditions are hypotheses of the conditional
results, not additional DRK axioms or an established admissible solution.

Restored a short reproductive co-determination section before the formal
definitions, explaining the maintained kernel, whole-state output, and
joint realization of admission and reproduction. T_K is consistently
called the kernel-generated closure operator; construction denotes the
procedure by which its action is realized.

The starting point is the published DRK paper (Zenodo 20598239, June 8, 2026),
with selected analytic repairs from the later local expanded rewrite.

## Structure

1. Position the contribution relative to classical kernel-first RKHS theory.
2. Explain reproductive co-determination and the whole-state meaning of the
   kernel-generated closure operator.
3. Define the joint closure proposal, generated admissibility, reproductive
   events, and reproductive branches.
4. State the restrictions on exact kernel return and whole-state admission.
5. Formulate analytic well-posedness through equivalent regularized
   presentations, with specified normalization and output identifications.
6. Describe the candidate positive holomorphic representation explicitly.
7. Derive normalized overlaps, phase–contrast, the half-Hessian identity,
   semipositivity, and the additional condition for a Kähler metric.
8. Discuss the construction and identification task left for future work.

## Mathematical decisions

- Retain the two published conditions `K proper-substate Sigma` and
  `K proper-substate Sigma'` separately. Do not impose strict growth from
  the input to the output, as the expanded rewrite did.
- Preserve admission as closure-produced standing. Every admitted input
  has a predecessor in the same admitted domain under the same kernel.
  Distinguish the technical well-posedness domain W_K from the admitted
  domain D_K, which additionally has prior closure and proper-carriage
  requirements.
- Distinguish one reproductive event from a branch that supports successive
  exact events. Finite predecessor and successor chains are proved
  conditionally on a reproductive branch.
- Treat closure requirements and their elementary consequences separately
  from the existence of a construction satisfying them.
- Require equivalent presentations to be identified independently of the
  equality of their computed limits; provide a common Hausdorff output
  representation and specify normalization as a map.
- Use a positive Hilbert kernel realization to justify finite nonzero
  sections and positive diagonal. Nonzero sections alone do not justify
  nonzero self-pairings in indefinite realizations.
- Apply holomorphicity to the raw kernel section. The phase–contrast
  relation retains the diagonal-potential correction and is stated as a
  differential-form identity with a fixed convention.
- Prove semipositivity from the overlap minimum and distinguish it from
  nondegeneracy of the metric.
- Omit the expanded rewrite's Euler/scalar, Heisenberg, dimension-selection,
  and geometric exclusion arguments, and the published physical
  counterfactual examples.
- Include no discussion of unitarity and no claimed concrete DRK realization.
- Use the author's name only, without an ORCID line.

## Reference role

Aronszajn supplies the classical RKHS background, with Paulsen and Raghupathi
providing a modern treatment of the positive-kernel construction and kernel
sections. Calabi situates the logarithmic comparison in classical kernel
geometry: twice the contrast is the local diastasis wherever the kernel
Hessian is nondegenerate. The half-Hessian identity also holds in the
degenerate case. Krantz and Griffiths–Harris support the standard complex
analysis and Kähler terminology. Logicality is
cited for the conceptual setting; the Fixed Point paper is cited for the
separate construction and identification task. No theorem in this proposal
assumes the Fixed Point paper's identification result.

## Verification

The proposal builds to nine pages with pdfLaTeX (TeX Live 2023) and latexmk.
The final log has no unresolved references, duplicate labels, overfull or
underfull boxes, or other warnings. All pages were rendered with Poppler and
visually inspected. Focused internal reviews checked the closure definitions,
the restored prior-closure requirement, and the conditional geometry proofs.
The Logicality and Fixed Point citation metadata were checked against their
live Zenodo records. The proposed manuscript has not been externally refereed.
