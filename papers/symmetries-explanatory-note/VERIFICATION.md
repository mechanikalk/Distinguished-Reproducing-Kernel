# Verification — September 18, 2026

The revised reading draft has **14 pages**, including its bibliography and the author-selected lower-dimensional illustration.

## Introduction preservation

The September 17 introduction and full draft are preserved under `archive/2026-09-17-first-full-draft/`. The original introduction SHA-256 remains:

`a824492e7f212a3549892a0ac4f3e804441279dafe8fe083b6ab562e1f99bce3`

The current introduction changes only the requested naming: “compact-dual object” and “compact-dual space” become “CH2/CP2 compact dual,” typeset mathematically. Exact comparison against those substitutions passes. With the expanded abstract, the final introductory paragraph continues on page 2; its prose is unchanged.

## Mathematical checks

`verification/check_algebra.py` passed **50 exact checks** using SymPy. Saved output is in `verification/algebra-results.txt`.

The current checks cover the signed metric determinants, finite group quotient, representation charges, Hermitian Lorentzian algebra, spinor dimensions, projective Killing generators, and preservation of the accepted introduction. Six checks belonging to the removed Mellin examples and standalone periodic-multiplicity counterexample were retired; the earlier checker and its results are preserved with the previous manuscript. The earlier scalar-algebra/cyclic-module argument is preserved in the archive; the current conclusion summarizes the public FPL closure classification.

These checks validate the retained algebraic examples and editorial preservation. The closing section attributes the boundary-response selection to the public FPL manuscript, Sections 3–7, and displays the resulting rank-one dimension count. The algebra checks are not an independent proof of the cited foundational selection argument.

## Build and document checks

- Built with `make pdf`, using `latexmk` and pdfLaTeX (TeX Live 2023).
- Final log contains no warnings, unresolved references/citations, or overfull/underfull boxes.
- All **43** labels are unique; every cross-reference resolves.
- All **19** bibliography entries are unique and all citations resolve.
- The PDF has 14 sequentially numbered pages, with no extracted unresolved-reference markers.
- The complete bibliography fits on page 14.
- Source hashes, PDF hash, page text lengths, and build results are recorded in `verification/build-results.json`.
- Local source hashes and additional literature access notes are recorded under `verification/`.

## Visual review

All 14 pages of the preceding draft were rendered with Poppler at 120 dpi and inspected. The title and introduction, prior-work section, geometric-data section, diagram, representation table, equation layout, section transitions, footers, and bibliography were checked. A bibliography spillover was removed by shortening explanatory reference annotations, without removing sources. A long DOI label was shortened to prevent poor line spacing. The bibliography page was rendered again after its final hyperlink correction. The current figure insertion and resulting pagination were reviewed as recorded below.

No clipping, overlaps, missing glyphs, or unreadable diagram labels were found. Temporary renderings and build files remain in the ignored `.build/` directory. The delivered reading copy is `pdf/symmetries-explanatory-note.pdf`.

## Lorentzian preview clarification

Replaced the sentence about a “different construction” with an explicit preview of the two-component-spinor/Hermitian-matrix determinant construction in Section 9. The rebuilt PDF still has 14 pages and no warnings. Extracted page text changes only on page 3, which was rendered again at 120 dpi and visually inspected. The previous full-page review remains applicable to the unchanged pages. No algebraic formulas were changed; the existing 56-check result remains applicable.

## Author-selected figure insertion

The screenshot supplied on September 18 at 10:38 is preserved byte-for-byte as `figures/compact-dual-lower-dimensional-analogue.png` (868 by 585 pixels). Figure 1 uses the full text width and trims only blank margins during typesetting. Its caption identifies the CH1/CP1 lower-dimensional analogue, the shared tangent frame, projection coordinate, metric conventions, and illustrative planar curves. The geometry section now refers to Figure 1 and explains the relation to complex-line slices of the full four-real-dimensional spaces. The existing carrier/frame diagram is Figure 2.

The final PDF has 15 pages, with Figure 1 on page 4. Pages 1 and 2 are unchanged in extracted text. All pages 3 through 15 were rendered and visually reviewed (pages 3--7 at 140 dpi and pages 8--15 at 110 dpi), including the reflowed representation table, equations, section transitions, and bibliography. No clipped content, overlapping labels, unresolved references, or build warnings were found. The accepted introduction and all mathematical formulas are unchanged; the previous 56 algebra checks remain applicable and were not rerun for this figure insertion. Current hashes and the figure provenance are recorded in `verification/build-results.json`.

The adjustable illustration remains available in `visualizations/`; its mathematical model and scope are recorded in `visualizations/README.md`.

## Geometric exposition and quotient clarification

Revised the early prose to develop the geometric arguments directly, with supporting numbered citations retained. Explicit FPL and DRK names now begin in Section 10; early references to a program, proposal, or named companion have been removed. The closing introduction states that the closure requirements apply simultaneously to the same kernel, operator, and admitted states.

The isometry paragraph now explains why both SU(3) and SU(2,1) use Z3 in their projective quotients, distinguishing that scalar centre from the Z2 in the local U(2) decomposition. Parker's Section 3.3 explicitly confirms the threefold cover for SU(2,1), consistent with the displayed determinant calculation.

The final PDF remains 15 pages. Pages 1, 3, and 15 have unchanged extracted text; page 2 and pages 4--14 were rendered at 110 dpi and visually inspected after the final changes. The figure, table, formulas, labels, page transitions, and text fit without clipping or overlap. The final build has no warnings, all 45 labels and 19 bibliography entries resolve, and all previously cited source keys remain in use. Every displayed equation block, the accepted introduction, and the selected image and caption are unchanged. The existing 56 exact algebra checks remain applicable and were not rerun for these prose edits.

## Title, SU(5) references, superstring comparison, and zeta wording

Promoted the former subtitle to the main title and updated the running header, PDF metadata, and README. Added citations for the SU(5) embedding and conventional 10 plus conjugate 5 fermion assignment; the previously vague dynamical consequences now identify proton decay mediated by the additional gauge bosons with that matter assignment. Primary source metadata and access scope are recorded in `verification/literature-sources.md`.

Added a short cited comparison with critical superstring theory after the ten cubic section modes. It distinguishes real target-spacetime dimensions from complex section modes and internal representation components. The abstract now states directly that gamma and zeta functions appear in the integral-transform and arithmetic descriptions. Section 6.4 displays Riemann zeta as an explicit factor of Gaussian Dedekind zeta. No RH discussion was added.

The PDF remains 15 pages with 22 bibliography entries. Resetting paragraph spacing within the bibliography lets all references fit on page 15 at the existing font size. The final build has no warnings or unresolved references. All 45 labels remain unique; all citations resolve. Every page was rendered at 100 dpi; pages 1, 8-11, and 15 were visually inspected. The remaining page bodies match the previously reviewed PDF exactly, with only the running header changed. The title, revised prose, citations, table, equations, and bibliography fit cleanly. The accepted introduction, displayed equation blocks, selected image, and figure caption are unchanged, so the earlier 56 exact algebra checks remain applicable and were not rerun.

## Selberg reference and superstring prior work

Added Selberg's original 1956 paper at the opening of Section 6.4, with a sentence connecting spectral traces, geometric sums, and the associated zeta function. Verified the source directly against the original proceedings scan, printed pp. 74-75. Added a short superstring-compactification paragraph in Section 2.1, citing Green-Schwarz-Witten Chapter 14 and explaining the conventional M4 x K6 route from ten-dimensional target spacetime to four-dimensional modes.

The final PDF remains 15 pages. All 23 references fit on the last page with 1pt inter-item spacing at the unchanged font size. The latest build has no warnings; all 45 labels and 23 bibliography entries are unique and all citations resolve. Rendered the final PDF at 90 dpi and visually reviewed all reflowed pages 2-15; page 1 is unchanged from its previous visual review. Figures, table, equations, headers, paragraph continuations, and citations fit without overlap or clipping. The accepted introduction and displayed equations are unchanged.

## Focused exposition and direct selection argument

Removed the gamma/zeta discussion from the abstract and deleted Section 6.4, including its Mellin and completed-zeta formulas. Removed the three references used only there: DLMF, the Casimir-intertwiner note, and Selberg. The SU(5) and superstring material remains.

Rewrote Section 10 to state the simultaneous response-model requirements first, then derive the complex scalar algebra, its one-dimensional cyclic module, and n-1=1 in the standard rank-one boundary comparison. Removed the repeated conditional terminology and standalone periodic-multiplicity counterexample. The conclusion remains explicitly scoped to the stated rank-one response model; no new derivation of its requirements from primitive closure is claimed. The final paragraph was shortened to a direct closing statement.

Removed the upper-right "Explanatory note" running header. The short title remains on the left. Kept the transport subsection heading with its opening equation after the reflow. The final PDF has 14 pages, 43 unique labels, and 20 cited bibliography entries. The build has no warnings or unresolved references, and all 50 current algebra checks pass. Pages 1, 2, and 8-14 were rendered at 100 dpi and visually reviewed; page bodies 3-7 are unchanged from the previous reviewed version. The approved introduction, figure image, and figure caption remain unchanged.

## Public-reference cleanup and title-page annotation

The title-page label now reads only “Explanatory note.” Replaced the private stabilizer, Dirac-analysis, and derived-correction bibliography entries with appropriate public sources or the self-contained calculation. Updated FPL, DRK and finite-symmetry entries to released Zenodo versions. Added the CH2 Hermitian calculus on arXiv and the compact-dual invariant calculus on Zenodo. All five Kreder entries are publicly released preprints with verified DOIs; none is described as peer reviewed. References are now ordered by first citation.

Added available journal DOIs and made DOI link labels consistent. Retained author-hosted links for the three sources without an identified DOI. All 16 DOI targets are embedded as functioning PDF URI annotations. The final bibliography uses ragged-right setting to avoid stretched lines and fits on page 14 at the existing font size.

The rebuilt PDF has 14 pages, 19 cited bibliography entries, 43 unique labels, and no build warnings or unresolved references. Reviewed the title page and citation-affected body pages at 100 dpi and the final bibliography at 120 dpi. The accepted introduction, every displayed equation, selected figure image and caption are unchanged. The existing 50 algebra checks were not rerun because this revision changes references and typography only. Source/PDF hashes and citation checks are recorded in `verification/build-results.json`.

## Closure exposition simplified

Removed the separate response-model setup and quadratic scalar-algebra proof from Section 10. The paragraph now explicitly attributes the boundary response to the non-projective reproductive closure argument in public FPL v6, Sections 3–7. The displayed calculation is the direct boundary count `dim_C E_boundary = n - 1 = 1`, hence `n = 2`. Updated the abstract to match. No earlier geometric, representation or spinor formulas were changed, and the approved introduction is preserved.

Rebuilt and rendered the changed title and closing pages at 100 dpi. The PDF remains 14 pages with 19 references and 43 labels. All references resolve and the final log has no warnings or box issues. The source and PDF hashes are updated in `verification/build-results.json`. This is an editorial simplification and attribution check, not a newly verified foundational proof; the existing 50 algebra checks concern the unchanged algebraic examples.

## Accepted quantum–Lorentzian abstract

Inserted the author's accepted abstract, leading with quantum kinematics, internal symmetry and Lorentzian spinor geometry from the compact dual. Removed prior-work comparisons from the abstract; the historical discussion remains in Section 2. Retained the precise claim of no independently postulated matter fields or gauge potentials.

Only the abstract source changed. The body text, displayed equations, approved introduction, bibliography and figure assets are unchanged. The PDF remains 14 pages. Pages 1–5 reflowed and were rendered at 100 dpi and visually inspected; page text on pages 6–14 matches the preceding reviewed PDF. All 19 citations and 43 labels resolve, and the final build has no warnings or box issues. Existing algebra checks were not rerun for this prose-only edit.

## Accepted title

Changed the title to “The CH2/CP2 Compact Dual: Quantum States, Symmetries, and Lorentzian Geometry” and synchronized the PDF metadata and README. The title fits in two lines at the existing size. Rendered the first page at 120 dpi and visually checked it. The accepted abstract is unchanged; all extracted page text on pages 2–14 is identical to the preceding reviewed PDF. The build has no warnings or box issues.

## Single-file TeX distribution

Created a self-contained TeX source with every input inlined, the bibliography included, and the selected illustration embedded as an ASCII PDF in a `filecontents*` block. The image retains all original RGB pixels, dimensions and crop; its alpha channel was verified fully opaque. No external project assets or shell escape are required.

Copied only that TeX file into an isolated directory and compiled it with pdfLaTeX/latexmk. The result has 14 pages, no warnings, and exactly the same extracted page text as the reading PDF. Verified the generated image PDF bytes and decoded RGB pixels, and rendered and visually inspected the figure page at 120 dpi. Details and hashes are in `verification/standalone-build-results.json`. The modular sources and reading PDF remain unchanged.
