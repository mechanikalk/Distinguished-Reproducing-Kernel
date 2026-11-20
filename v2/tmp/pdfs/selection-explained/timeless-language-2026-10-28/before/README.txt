Why Exact Return Selects the Complex Dual Pair
Standalone explanatory note, October 27, 2026; revised October 28, 2026.

Main source: main.tex
Comparison record, interference example and visual: comparison-basics.tex
Common reconstruction and normalization: main.tex
Comparison-derived metric and measure distinctions: evaluation-geometry.tex
Matrix tutorial and six vector illustrations: matrix-tutorial.tex
Datum-to-dimension calculation: selection-chain.tex
Inseparable dual kernel faces, common return and covariance: dual-realization.tex
Worked quaternionic/octonionic exclusions: noncomplex-examples.tex
Export: output/pdf/selection-explained.pdf (relative to the v2 repository).

The note explains the existing selection construction for readers with
engineering, mathematics, or physics backgrounds. It includes notation,
explicit matrices, diagnostic counterexamples, a real archetypal
exclusion, and worked quaternionic and octonionic appendices.
The opening explains individual strength, overlap magnitude, relative
phase, interference of combinations, reproduction-fixed integration weights, carried frame
phase, and repeatable succession before introducing matrix properties.
It distinguishes comparison values, integration weights, local metric,
and geometric volume. The matrix tutorial develops inner products, relative complex phase,
the adjoint as transport of a measurement, unitarity, self-adjointness,
skew-adjoint generators, and their Hamiltonian interpretation.
The rest of the note develops admission and predecessor events, the
two evaluated return laws, kernel-derived inner products, the homogeneous
commutator and tangent trace correction, exact carrier exhaustion,
recovery of the canonical companion, and recursive return on both signs.
Evaluation ledgers show the simultaneous contradictions in the excluded
profiles. A provenance table identifies which construction supplies
each requirement.
Additional transitions reconcile coordinate and section inner products,
derive the tangent trace correction by the quotient rule, explain why
the generated event is its own quarter turn, and display the complete
constructed state update. A worked projection argument gives the upper
dimension bound before trace balance. A four-family overview precedes
the exclusions, whose norm-cubic profile is motivated by multiplicative
and unit covariance without a uniqueness claim for that profile.
The new interference visual and the six existing tutorial illustrations
use automatic figure numbering, followed by the covariance diagram.

The October 28 update develops the two faces as one duality-linked kernel
object. Reciprocal reflection determines either face from the other;
the common U(2) stabilizer induces the same return on both section families.
A commuting diagram, a 27/64 and 64/27 reciprocal example, homogeneous
Lie blocks, and the paired quarter-turn sections explain how one exact
return propagates to both faces and persists at every recursive event.
Projecting a motion onto a face means taking its induced action on that
face's section carrier. The compact ten-dimensional section space and
the noncompact infinite-dimensional RKHS retain their separate carriers.

Source correspondence is listed in Appendix C. The sources checked are
the copied geometric Lean modules under
research/hilbert-polya/Drk/Papers/NoFreeParameters/ and the selection
manuscript at
papers/no-free-parameters/revisions/2026-10-19-fixed-point-law/main.tex.
The copied geometric baseline is the reduced October 23 paper source,
preserved as research commit d581743 on October 24.
An October 27 source comparison also matched all 20 cited entries
against the full fpl/v2 working tree at HEAD 930f793, ignoring comments
and whitespace. This was a source identity check, not a new Lean build.

The second correspondence table cites the October 28 current-tree modules
KernelCompactDuality, CompactDualLieAlgebra, ConstructedDualReturn, and
ConstructedDualUniqueness under Drk/Papers/NoFreeParameters/.
checks/compact-dual-determination.json records their source hashes and
the passed make check run: 410 check targets, 4215 theorem reports, and
only standard Lean axioms. These additions are distinguished from the
older copied baseline in the note's provenance appendix.

This is a separate explanatory artifact. The unitary-return paper and
the Lean sources were not edited.

Local PDF build:
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex
