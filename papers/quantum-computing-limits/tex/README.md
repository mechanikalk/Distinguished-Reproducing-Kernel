# TeX Source

Primary manuscript source:

- `main.tex`: full working manuscript for the FPL/DRK quantum-computing-limits paper.
- `outline.tex`: earlier theorem-spine outline retained as a planning artifact.

Generated review PDF:

- `../pdf/quantum_computing_limits.pdf`

Build from the repository root with:

```sh
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=/private/tmp/fpl-qcl-build papers/quantum-computing-limits/tex/main.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=/private/tmp/fpl-qcl-build papers/quantum-computing-limits/tex/main.tex
cp /private/tmp/fpl-qcl-build/main.pdf papers/quantum-computing-limits/pdf/quantum_computing_limits.pdf
```
