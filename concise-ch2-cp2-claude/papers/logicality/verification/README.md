# Verification evidence

[../verification.json](../verification.json) is the current record. The
`self-representation-module-build`, `self-representation-targeted`, and
`self-representation-make-check` logs and audits record the own-checker
extension: 48 modules, 839 explicit declarations and 599 theorem reports.
The 103 additions and 47 regressions are mapped in
[self-representation-interpretation.json](self-representation-interpretation.json).
The declaration/import inventory is [full-datum-audit.json](full-datum-audit.json).

The independent entry builds. All 599 theorem reports passed fresh compilation
across 12 Logicality targets, including 103 new reports and 47 regressions.
Repository `make check` passed, revalidating 413 cached targets and 4,441 reports
and running the repository diagnostics and tests. Only `Classical.choice`,
`Quot.sound` and `propext` occur in the checked axiom sets.

[self-representation-source-comparison.json](self-representation-source-comparison.json)
compares this stage with the checksummed
[pre-self-representation snapshot](pre-self-representation-manifest.json).
All 109 prior mathematical supplier files, 11 prior check files and three
toolchain/package records are unchanged. The entry adds eight imports; the check
registry adds exactly one 103-report target. The exact request is preserved in
`proposals/2026-10-28-self-representation-blueprint.txt` and reviewed in
[../self-representation-review.md](../self-representation-review.md).

`SelfRepresentationDependencyAudit.lean` exports compiled theorem types and
proof bodies for 16 key roots. Its graph traverses 22,505 dependencies, including
1,369 local declarations. The review checks premise binders, the permitted
axioms, missing/opaque local dependencies and required supplier paths through
actual child-list reconstruction, the unchanged checker, exact numerical
substitution, inverse-unitary kernel recovery and the full reproductive
specification. It also verifies that the new diagonal proofs do not depend on
`godelNFormula_unprovable`. Its evidence is
`self-representation-compiled-dependencies.json.gz` and
`self-representation-dependency-review.json`.

Run `lake env lean papers/logicality/verification/SelfRepresentationDependencyAudit.lean`,
then `python3 papers/logicality/verification/review_self_representation_dependencies.py`
to regenerate that audit. The tooling is outside the active library. This stage
proves same-checker instance representation and semantic diagonalization; it
does not establish internal diagonal derivability, Gödel II, source-admission
arithmetization, internal authority, extracted proof search or recursive native
algorithm execution.

The preceding `representation-module-build`, `representation-targeted`, and
`representation-make-check` logs and audits record the historical finite-verification
extension: 40 modules, 710 explicit declarations and 496 theorem reports.
The targeted audit freshly checked all 496 reports. Repository integration passed
412 targets with 4,338 reports. The 54 additions and
46 regressions are mapped in
[representation-interpretation.json](representation-interpretation.json).

[representation-source-comparison.json](representation-source-comparison.json)
compares that historical stage with the checksummed
[pre-internal-representation snapshot](pre-internal-representation-manifest.json).
All 104 prior mathematical supplier files, 10 prior check files and three
toolchain/package records are unchanged. The entry adds five imports; the check
registry adds exactly one 54-report target. The exact request is preserved in
`proposals/2026-10-28-internal-representation-blueprint.txt` and reviewed in
[../internal-representation-review.md](../internal-representation-review.md).

`RepresentationDependencyAudit.lean` exports actual compiled theorem types and
proof bodies for 12 key roots. Its graph traverses 22,266 dependencies, including
1,193 local declarations. The review checks premise binders, the permitted
axioms, missing/opaque local dependencies, and required supplier paths through
the checked finite derivations and full reproductive specification. Its evidence
is `representation-compiled-dependencies.json.gz` and
`representation-dependency-review.json`. That earlier audit did not certify the
extension's own checker representation, extracted proof search, internal authority
or recursive native execution.

Run `lake env lean papers/logicality/verification/RepresentationDependencyAudit.lean`,
then `python3 papers/logicality/verification/review_representation_dependencies.py`
to regenerate that audit. The tooling is outside the active library.

The preceding `quantified-*` logs and audits describe the 35-module,
640-declaration, 442-report baseline, with 411 repository targets and 4,284
reports. Its 69 additions and 23 regressions are mapped in
[quantified-interpretation.json](quantified-interpretation.json). Those historical
records retain the hashes for their own stage, not the current expanded entry
and inventory. The existing `output/logicality_lean.txt` export also belongs to
that baseline and has not been regenerated in this implementation pass.

[quantified-source-comparison.json](quantified-source-comparison.json) compares
the additions with [pre-quantified-verification.json](pre-quantified-verification.json).
The preceding `formula-*` logs checked the 30-module, 373-report baseline.
The exact new blueprint is preserved under
`proposals/2026-10-28-quantified-godel-blueprint.txt`.

`QuantifiedDependencyAudit.lean` independently exports actual compiled type and
proof-body references for the substitution, checking, diagonal and full-event
results, traversing external dependencies too. Its generated graph and reviewed
summary are `quantified-compiled-dependencies.json.gz` and
`quantified-dependency-review.json`. This tooling is outside the active library.
The audit checks theorem binders as well as axioms; it does not establish the
paper's intended-theory identification or internal authority.

Run `lake env lean papers/logicality/verification/QuantifiedDependencyAudit.lean`,
then `python3 papers/logicality/verification/review_quantified_dependencies.py`
to regenerate the dependency audit. The second command also verifies the
permitted axiom set, expected premise binders and required supplier paths.

`pre-formula-diagonal.tar.gz` preserves the verified 26-module, 313-report
baseline. [formula-source-comparison.json](formula-source-comparison.json) records
unchanged previous Lean suppliers, check files and package pins. The current
proposal review and preserved input/diagnostic logs are under
[../proposal-review.md](../proposal-review.md) and `proposals/`; these historical
proposal sources are not imported. The `recursive-*` logs describe the preceding
baseline.

`pre-recursive-traces.tar.gz` preserves the verified twenty-module, 216-report
baseline. Prior Lean suppliers, prior check files and package pins remain
byte-identical; [recursive-source-comparison.json](recursive-source-comparison.json)
records the comparison. The new beta-coding source comes from the existing pinned
mathlib revision. The `execution-*` evidence describes the preceding baseline.

`pre-native-execution.tar.gz` preserves the verified sixteen-module, 169-report
baseline and its verification record. All previously verified Lean suppliers and
package pins remain byte-identical, as recorded in
[execution-source-comparison.json](execution-source-comparison.json). The
`arithmetic-*` logs describe that preceding baseline, including its 62 arithmetic
additions, not the latest 47 execution/graph theorems.

`pre-arithmetic-interpretation.tar.gz` preserves the verified twelve-module,
107-report baseline and its verification record. All previously verified proof
suppliers and package pins remain byte-identical, as recorded in
[arithmetic-source-comparison.json](arithmetic-source-comparison.json). The prior
`native-*` logs check that baseline's 40 additive-fragment additions; they do not
check the subsequent 62 arithmetic additions.

`pre-native-interpretation.tar.gz` preserves the start of this pass, including the
previous verification record. During that earlier pass, previous proof suppliers were restored to its verified
source inventory after restoring DomainSelection. That file had
again been replaced by its superseded weak source before the pass began;
[native-source-comparison.json](native-source-comparison.json) records the exact
hashes and restoration. The historical source is not imported.

The `internal-module-build`, `internal-targeted`, and `internal-make-check` logs
record the preceding eight-module, 67-report state. The `full-datum-build`,
`full-datum-targeted`, and `full-datum-make-check` logs record the preceding
six-module, 48-report repair. They do not check the 40 native-fragment additions.

`pre-internal-obligations.tar.gz` captures the tree at the beginning of the
preceding pass. [internal-preexisting-regression.json](internal-preexisting-regression.json)
records its analogous DomainSelection restoration. The final logs named in the
current verification record are authoritative for the current files.

`pre-full-datum-repair.tar.gz` is a checksummed historical snapshot of the removed
weak interface, checks and documentation. It is superseded evidence, not an
available Logicality library or a source of current claims. Its manifest records
its contents. `removed-compiled-artifacts.json` records removal of the stale Lean
artifacts for those deleted modules.

Older `phase1`, `pre-fidelity`, `pre-domain-selection`, `domain-selection`,
`obligations`, `module-build` and `lean-checks` records describe previous code.
Their compilation does not validate the withdrawn paper-level inferences.
`latex-build.log` is historical; these code passes did not rebuild the PDF.

Run `python3 papers/logicality/verification/audit_full_datum.py` from the v2 root
to refresh the declaration/source inventory and verify removal/import boundaries.
Run the Lean commands in [../lean.md](../lean.md) separately for proof checking.
