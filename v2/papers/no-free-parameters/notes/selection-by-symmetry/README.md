# From one direction to the compact dual

Karl J. Kreder III, working paper, December 11, 2026.

The eight-page argument starts with exact return. The first four pages ask when a state can select a new direction from one unit vector and a frame phase. Pages 5 and 6 determine the kernel from polynomial tests. Pages 7 and 8 identify the compact dual and construct a returning state. The earlier comparison of specific kernels is independent of this argument and appears only in Appendix D.

## Read or rebuild the paper

The repository copy of the PDF is `v2/output/pdf/selection-by-symmetry.pdf`. From the source directory run the following commands using TeX Live with newpx, Source Sans Pro and the other packages loaded by `main.tex`.

```sh
pdflatex -halt-on-error -interaction=nonstopmode -jobname=selection-by-symmetry main.tex
pdflatex -halt-on-error -interaction=nonstopmode -jobname=selection-by-symmetry main.tex
```

The second pass resolves internal links and equation references. All three vector figures are included. To regenerate them, run `python3 figures.py` with ReportLab. The paper builds independently of Lean.

| File | Contents |
| --- | --- |
| `main.tex` | Page layout, bookmarks, macros and manuscript order |
| `direction.tex` | Datum, input symmetries, dimension and four-step cycle |
| `reconstruction.tex` | Uniform sampling on the ball and the power series |
| `dual.tex` | Reciprocal reflection, the two spaces and the full event |
| `proofs.tex` | Appendices A and B on uniqueness, measures, varying the weight and the dual metrics |
| `sources.tex` | Appendix C on the scope of the Lean proofs |
| `exclusions.tex` | Appendix D on three independent failures of reconstruction |

## Check the formal statements

The local project includes the DRK Lean library. Place this folder at `v2/papers/no-free-parameters/notes/selection-by-symmetry` in a checkout with the imported library modules already compiled. Run `sh verify.sh` from this folder. The script checks `Check.lean` with warnings treated as errors. The file `axioms.txt` records the output for 18 declarations, including four proved in this folder. The checks were run against the v2 working tree with repository HEAD `faf9fed5e9cfb35206e71adf5fcee9de6144d66b`.

The local equivalence uses a coordinate anchor, a nonzero perpendicular vector and invariance under all determinant-one unitaries fixing that anchor. Uniqueness of the unit companion uses the prescribed determinant. The quarter turn supplies one event that realizes the symmetry requirements. The analytic argument for the kernel and the metric calculations are in the paper. A derivation of the structural assumptions from the primitive datum remains open.

## Earlier work

The previous explanatory paper is in `v2/papers/no-free-parameters/notes/datum-to-compact-dual/`. That paper uses a pair of displacements and a separate condition on continuous frame phase. The symmetry argument here has its own hypotheses. The technical manuscript is in `v2/papers/no-free-parameters/revisions/2026-10-19-fixed-point-law/`.
