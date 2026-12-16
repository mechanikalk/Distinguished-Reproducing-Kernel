# Working revision: remove state growth

Author instruction, October 26, 2026: remove the growth claim.

`main.tex` derives from the frozen local companion at `../../tex/main.tex`.
It removes `Λ ⊊ Λ′` and `Σ ⊊ Σ′` throughout, retaining proper carriage of
B or K in both admitted states. Stationary and periodic whole-state histories
are explicitly allowed. The successor is existentially quantified in reproduction
and reproduction failure.

This is unpublished. The remaining authority/metatheoretic claims are under review;
see `../../review.md` and `../../claims.md`. Published artifacts and their source
manifest were not overwritten.

Build from this directory:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=../../../../output/pdf/logicality-2026-10-26 main.tex
```

The desktop LaTeX editor also compiles this project with `main.tex` as its main
file. The rendered PDF is `output/pdf/logicality-2026-10-26/main.pdf` relative to
the v2 root.
