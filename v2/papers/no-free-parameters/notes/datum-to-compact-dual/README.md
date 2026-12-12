# From the datum to the compact dual

Working paper, December 11, 2026. The first nine pages give the selection argument. The six appendix pages supply the exclusion proofs, matrix derivation, integration measures, metric and formal references.

## Rebuild the paper

Run these commands in this directory with a full TeX Live installation.

```sh
pdflatex -halt-on-error -interaction=nonstopmode -jobname=datum-to-compact-dual main.tex
pdflatex -halt-on-error -interaction=nonstopmode -jobname=datum-to-compact-dual main.tex
```

The second pass resolves the equation numbers, page references and links. The PDF in the repository is `v2/output/pdf/datum-to-compact-dual.pdf`. This source builds independently of the rest of the repository. The vector figures are included. To regenerate them, run `python3 figures.py` with ReportLab installed.

| Source | Material |
| --- | --- |
| `main.tex` | Page design, definitions and manuscript order |
| `datum.tex` | The datum, dot product example, reconstruction and the four families |
| `selection.tex` | Length preservation, the unit anchor and frame phase |
| `dual.tex` | Recurrent state, the geometry of the dual pair and the reconstruction check |
| `exclusions.tex` | Appendix A on the three noncomplex profiles |
| `calculations.tex` | Appendices B through D on the generator, measures and geometry |
| `correspondence.tex` | Appendix E on Lean declarations |

## Check the new upper bound

The file `AnchorBound.lean` proves the two-input argument on page 5. Given an admitted state of the specified complex construction and a unit entering anchor, its final theorem `Drk.FPL.AnchorBound.dimension_le_two` gives the upper bound before frame-phase balance. It uses the existing exact-return implication for unitarity. The final rank argument uses the injectivity of the two linear readings.

The proof needs the existing DRK Lean project. In a built checkout, place this directory at `v2/papers/no-free-parameters/notes/datum-to-compact-dual`. From that directory run

```sh
sh verify.sh
```

The script compiles the new module with warnings as errors in a temporary directory. It then imports the module and the supporting library declarations and prints axiom dependencies for the 16 declarations listed in `Check.lean`. The earlier proof by the trace-shifted quadratic remains in the library.

The local check used Lean 4.29.1 and the existing compiled dependencies of the v2 project, with repository HEAD at `faf9fed5e9cfb35206e71adf5fcee9de6144d66b`. The companion file `axioms.txt` records the output. The only dependencies reported across those declarations were `propext`, `Classical.choice` and `Quot.sound`. These checks cover the named statements. The independent analytic derivations in Appendices C and D are supplied on paper.

## Prior manuscripts

Paths are relative to `v2`.

- `papers/no-free-parameters/revisions/2026-10-19-fixed-point-law/main.tex` gives the technical manuscript.
- `papers/no-free-parameters/notes/2026-10-27-selection-explained/main.tex` is the earlier explanatory guide.
- `papers/no-free-parameters/notes/selection-outline/main.tex` contains the proposed outline and sample pages.

