Why Exact Return Selects the Complex Dual Pair
Standalone explanatory note, October 27, 2026; revised October 30, 2026.

Main source: main.tex
Relational consistency, exact return and space orientation: spaces-orientation.tex
Comparison record, interference example and visual: comparison-basics.tex
Common reconstruction and normalization: main.tex
Comparison-derived metric and measure distinctions: evaluation-geometry.tex
Matrix tutorial and six vector illustrations: matrix-tutorial.tex
Datum-to-dimension calculation: selection-chain.tex
Inseparable dual kernel faces, common return and covariance: dual-realization.tex
Worked quaternionic/octonionic exclusions: noncomplex-examples.tex
Export: output/pdf/selection-explained.pdf (relative to the v2 repository).

The note explains the selection construction for readers with
engineering, mathematics, or physics backgrounds. It includes notation,
explicit matrices, diagnostic counterexamples, a real archetypal
exclusion, and worked quaternionic and octonionic appendices.
The introduction states the selection problem and gives the reading map.
Section 1 puts relational consistency first through the internal ratio
of combined signal strength to the sum of individual strengths. A
90-degree/60-degree vector diagram shows why separate strength checks
miss a relational change and why common scaling cannot repair it.
Phase-shifted combinations recover the imaginary part of the overlap;
the Gram table then predicts all combinations. The existing cube's
side ratios, face area and volume provide geometric support. An
area-preserving stretch and its three-dimensional counterpart show
why a correct total does not establish correct relationships.
Successive faulty reconstructions compound an internal discrepancy;
a common change of units is not interpreted as physical growth.
A coordinate-change example distinguishes faithful transformation of
the evaluation rule from an independently chosen repair. Any required
basis or normalization correction must belong to the same reproductive
rule and recover all required readings at its completion. The note then
introduces the abstract collection of complete states,
the geometric label domain, its finite tangent/label carrier, and the
Hilbert space of kernel sections. It defines a Hilbert space and RKHS,
explains continuous point evaluation, and separates label dimension
from section-space dimension. The comparison discussion then explains
individual strength, overlap magnitude, relative
phase, interference of combinations, reproduction-fixed integration weights, carried frame
phase, and repeatable succession before introducing matrix properties.
It distinguishes comparison values, integration weights, local metric,
and geometric volume. The matrix tutorial develops inner products, relative complex phase,
the adjoint as transport of a measurement, unitarity, self-adjointness,
skew-adjoint generators, and their Hamiltonian interpretation. Its
opening preview contrasts the calculated pair return diag(J,0) with
the distinct unitary extension diag(J,1): the selection test concerns
the same generated event, not arbitrary extensions of a plane rotation.
The rest of the note develops admission and predecessor events, the
two evaluated return laws, kernel-derived inner products, the homogeneous
commutator and tangent trace correction, exact carrier exhaustion,
recovery of the canonical companion, and recursive return on both signs.
Evaluation ledgers show the simultaneous contradictions in the excluded
profiles. A provenance table identifies which construction supplies
each requirement.
The exposition reconciles coordinate and section inner products,
derives the tangent trace correction by the quotient rule, explains why
the generated event is its own quarter turn, and displays the complete
constructed state update. A worked projection argument gives the upper
dimension bound before trace balance. A four-family overview precedes
the exclusions, whose norm-cubic profile is motivated by multiplicative
and unit covariance without a uniqueness claim for that profile.
The combined-signal visual, the square-to-rectangle visual, the interference visual and the six matrix tutorial illustrations
use automatic figure numbering, followed by the covariance diagram.

The duality section develops the two faces as one duality-linked kernel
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

The second correspondence table cites the modules
KernelCompactDuality, CompactDualLieAlgebra, ConstructedDualReturn, and
ConstructedDualUniqueness under Drk/Papers/NoFreeParameters/.
checks/compact-dual-determination.json records their source hashes and
the passed make check run: 410 check targets, 4215 theorem reports, and
only standard Lean axioms. These modules were verified on October 28,
2026, separately from the copied geometric baseline identified above.

This is a separate explanatory artifact from the unitary-return paper.
The manuscript presents the mathematical argument without drafting-history
language; this README retains the dated source-verification record.

Local PDF build:
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex
