# Source and editorial notes

## Editorial choices

- The former subtitle, "The CH2/CP2 Compact Dual and Its Physical Representations," is now the main title. The left running header and PDF metadata use the same naming; the upper-right draft label has been removed.
- The introduction retains the user's accepted prose, with only the September 18 naming substitutions to CH2/CP2 compact dual. Its final promise of geometric uniqueness is unchanged. The prior draft and its original hash are archived.
- The body follows the agreed object-first arc and treats CH2 and CP2 as realizations of one linked compact-dual structure.
- Geometry, group actions, and physical representations are introduced through concrete examples before terminology is used heavily.
- Explicit FPL/DRK names now appear only in the closing section and bibliography. Supporting numbered citations remain throughout. Early references to a program, proposal, or named companion construction have been replaced by direct geometric explanations.
- The projective isometry discussion explains why both SU(3) and SU(2,1) have a Z3 scalar centre: both act on C3. It distinguishes this from the Z2 quotient in U(2) = (SU(2) x U(1))/Z2, with a forward reference to that displayed decomposition.
- The original thermodynamic survey and boundary-gap mass claim are omitted to keep this note focused. A brief, cited comparison with the ten real target-spacetime dimensions of critical superstring theory now follows the cubic section-mode count; it distinguishes the spaces being counted and leaves any map between them to a further construction.
- The group derivation uses the more precise carrier/frame determinant datum from the existing finite-symmetry companion.
- The circle convention is Phi(A,B,zeta) = (zeta^-2 A,zeta^3 B), so V has Y=-1/3 and W has Y=+1/2. Reversing zeta recovers the existing companion's convention.

## Point requiring author review

The accepted introduction promises a mathematical explanation of why the geometry is unique. Section 10 now summarizes the selection argument attributed to the public FPL manuscript, Sections 3–7, and follows it with the rank-one boundary dimension count. The separate response-model assumptions and quadratic-algebra derivation have been removed. This is an attributed explanatory summary, not a new independent proof of the foundational closure-to-exhaustion step. The author's introduction is unchanged.

The combined-group theorem is exact for (V,W,Omega). A physical field spectrum, chiral assignments, generation count, connection dynamics, and Lorentzian soldering remain separate realization questions. These are described at the point where they enter rather than collected into a warning section in the paper.

## Local source map

Main workspace: `/Users/socrates/projects/physics/fpl`.

| Source | Relevant material |
| --- | --- |
| `papers/no-free-parameters/tex/compact-dual-kernel.tex` | Cartan duality, signed Kähler potentials, metric determinant, canonical/anticanonical lines. |
| `papers/no-free-parameters/tex/no-free-parameters-hybrid.tex` | September 12 selection scope and geometric coverage discussion. |
| `papers/u2-stabilizer-selection/tex/main.tex` | Lifted/effective point stabilizer and local rank-two Hermitian frame. |
| `papers/finite-closure-symmetry-ch2/tex/main.tex` | Specified finite determinant datum, combined group, exact Z6 quotient. Its older upstream uniqueness language is not treated as a new proof. |
| `papers/distinguished-reproducing-kernel/tex/main.tex` | Current pair-valued primitive, proper carriage, admission, and whole-state content. |

Later working corrections are in `/Users/socrates/Documents/New project 3/branches/drk-derived-closure`:

| Source | Relevant material |
| --- | --- |
| `DRK_REQUIREMENT_CORRECTION.md` | September 16 correction: C7/cyclic exhaustion is not derived from the primitive datum. |
| `papers/no-free-parameters/tex/conditional-response-model.tex` | Conditional quadratic-response model and rank-one geometric recognition. |
| `papers/no-free-parameters/analysis/compact-dirac-closure-note.tex` | Canonical versus twisted Spin-c structures, cubic zero modes, O(9) determinant. |
| `papers/no-free-parameters/analysis/dirac-selection-note.tex` | Non-selection result for the specified compact whole-state realization; no automatic unique Dirac successor is claimed here. |

The bibliography also cites primary expositions by Parker, Baez–Huerta, Tong, Dai, and Dreiner–Haber–Martin. Public URLs are embedded in the PDF. A source manifest records the local source hashes used for this draft.

## September 18 additions

The requested name appears in the title, abstract, introductory naming, diagram, and concluding references to the object. The slash is explicitly defined as duality, not a quotient. The original prose and arc of the approved introduction are otherwise preserved.

The prior-work section uses Witten's verified 1981 Kaluza–Klein program as context. Access to its full text was not obtained, so the note does not attribute a specific CP2 compactification to Witten. Dolan and Nash supply a directly verified CP2 precedent. Penrose's CP3 connection is explained through projective lines, appropriate twistor domains, holomorphic cohomology, and the self-dual Ward correspondence. The introductory statement about usual theoretical practice is read as the author's orientation for this note; the historical section records important geometric precedents.

Section 6 gives substantive content to the proposed removal of independent field/gauge postulates. It includes explicit Killing generators, the nonconstant-section distinction on CP2, and an induced Chern connection. It explains that intrinsic geometry can avoid gauge choices while local frames still obey gauge transformation laws. Killing generators alone do not establish arbitrary local interacting dynamics, and the determinant-line example is not passed off as a derivation of the full strong/electroweak connection.

The gamma/zeta subsection and abstract mention were removed at the author's request to keep the presentation focused. The DLMF, Casimir-intertwiner, and Selberg references were used only there and have also been removed from the active bibliography. Their earlier source checks remain in the historical verification notes. The local geometric-transport source remains `papers/no-free-parameters/tex/anchor-response-transport.tex`.

## Tangent-space visualization and prose preview

The vague reference to Lorentzian signature belonging to a different construction is replaced by a short preview naming the Hermitian matrices and their determinant's time-minus-space form. An accompanying interactive preview shows exact complex-line CH1/CP1 slices, represented by hyperboloid and sphere patches with an identified tangent plane. It does not depict the full four-real-dimensional manifolds or claim a canonical touching embedding. The hyperboloid uses the Minkowski-induced positive-definite surface metric. Its coordinate embedding must not be confused with the physical Lorentzian construction in Section 9.

The prior-work section includes superstring compactification, citing Green-Schwarz-Witten Chapter 14. The SU(5) and superstring references are retained after the gamma/zeta removal.

## Public-reference revision

The source tables above are a historical record of development, not the current bibliography. The active manuscript cites only public arXiv/Zenodo releases for Kreder: Hermitian calculus (arXiv:2606.26129), compact-dual calculus (10.5281/zenodo.20808944), finite symmetry (10.5281/zenodo.20361800), DRK v5 (10.5281/zenodo.20598239), and FPL v6 (10.5281/zenodo.20596855). Internal stabilizer, Dirac-analysis and correction notes are no longer bibliography entries. The closing section cites the published classification and supplies its dimension count. The title page now says “Explanatory note.”

## Accepted abstract

The abstract now leads with the common geometric source of quantum state spaces, particle symmetries and Lorentzian kinematics. It uses the author's accepted wording, including the absence of independently postulated matter fields or gauge potentials. Prior-work comparisons remain in Section 2. No body text changed.

## Accepted title

The current title is “The CH2/CP2 Compact Dual: Quantum States, Symmetries, and Lorentzian Geometry.” PDF metadata and the README match. Earlier title choices above are editorial history.
