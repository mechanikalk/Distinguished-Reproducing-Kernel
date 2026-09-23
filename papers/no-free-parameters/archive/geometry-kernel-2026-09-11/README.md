# No Free Parameters: The Fixed Point Law — proposed revision

This is a proposed manuscript dated September 11, 2026. It develops the FPL geometric argument around the simultaneous closure test and extends the identification to the compact-dual kernel in its positive determinant-line representation. It does not require existence or uniqueness of a full admissible closure solution.

## Files

- `main.tex`: editable manuscript.
- `compact-dual-kernel.tex`: included Sections 7–8, containing the compact dual, determinant-line identification, kernel reproduction, and weight comparison.
- `No_Free_Parameters_Fixed_Point_Law_Proposed_Revision.pdf`: compiled reading copy.
- `REVISION_NOTES.md`: substantive changes, theorem scope, and remaining identification question.
- `Makefile`: reproducible LaTeX build.
- `verification/`: exact curvature, monomial-moment, and determinant/covariance checks, with their results.

Build with TeX Live and latexmk:

```sh
make pdf
```

This proposal preserves the original working source and the downloaded published version. It has not been uploaded to Zenodo.

The earlier nine-page geometry-only proposal is preserved under `../output/fpl-kernel-extension-2026-09-11/before/` in the workspace. The current manuscript has fourteen pages. The new kernel theorem identifies weight three once the determinant representation is specified; deriving that representation from the full joint closure requirements remains an explicit question.

The foundational reference is the companion DRK proposed revision of September 11, 2026. The bibliography identifies it as a working manuscript, without assigning the older published version's DOI to this new text.
