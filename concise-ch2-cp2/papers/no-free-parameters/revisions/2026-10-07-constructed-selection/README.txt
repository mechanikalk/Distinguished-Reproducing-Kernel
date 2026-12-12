Exact Closure and Four-Family Selection
Version 1.1 -- October 17, 2026

This is a separate selection manuscript synchronized to the verified v2 Lean
development. The imported published paper and its source are unchanged.

Editable standalone source: main.tex
Current PDF export (relative to the v2 root):
  output/pdf/constructed-selection-v1.1/constructed-selection-v1.1.pdf

Historical version 1.0 Lean source freeze (unchanged):
  output/lean-freeze/2026-10-07-constructed-selection-v1/source.tar.gz
Archive SHA-256:
  947697576e72f87bbcdb256ac0ae57934058dd0707024452b61adb09e24b768d
The freeze includes its own manifest, pinned dependency revisions, source
assets, verification record, and restore instructions. It preserves the
checked working tree, including uncommitted files, without claiming a new
Git commit or an archived binary build cache.

Central result:
Within the specified R, C, H and O reproductive construction families,
only CH2 and CP2 satisfy the full joint reproductive requirements.
The manuscript defines all four kernel-and-return families explicitly.
The R/H/O admitted domains are empty. In the complex family, nonempty
admission is possible exactly at n=2, with n any natural number. The unit
anchor and same-generator trace conditions remain explicit in that family
definition. Both signs have recursive analytic realizations. Rule/history
uniqueness is relative to the complete implemented generating specification
and an initial state. Families are the search input, not a classification
of arbitrary kernels and actions on every manifold with those scalar labels.

Verification:
October 17: 389 Lean check targets, 3,709 axiom-dependency reports and 3,919
build jobs passed, together with the candidate ledger, its eight tests and
the exact calculation checks. Four targets were rechecked and 385 used
validated incremental results. The counts are audit reports, not counts
of new independent theorems.
Only Classical.choice, Quot.sound and propext are permitted by that audit.
Current record and compiled dependency paths:
  checks/datum-selection-dependency-trace.json
  checks/datum-selection-compiled-paths.json
  checks/datum-selection-connections-make-check.log
The source hashes in that record identify the current proof connections.
Version 1.0's 115-check / 1,272-report freeze remains historical; no new
Lean source archive or clean Git commit is claimed by this manuscript edit.

The source is editable in the built-in LaTeX editor. The current PDF export
and its verification record are kept separately from the preserved version
1.0 export. See output/pdf/constructed-selection-v1.1/verification.json.

Re-export from the v2 root using an existing TeX installation:
  mkdir -p tmp/pdfs/constructed-selection-v1.1
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory=tmp/pdfs/constructed-selection-v1.1 papers/no-free-parameters/revisions/2026-10-07-constructed-selection/main.tex
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory=tmp/pdfs/constructed-selection-v1.1 papers/no-free-parameters/revisions/2026-10-07-constructed-selection/main.tex
Inspect the PDF and log before replacing the verified exported copy.
