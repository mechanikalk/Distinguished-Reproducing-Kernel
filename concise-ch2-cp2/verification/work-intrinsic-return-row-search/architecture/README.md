# A module map for unique closure

This audit describes [the signed checkpoint b67a28a69](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/commit/b67a28a699def7b90fc5af28f4a0b5c19d781e89). The later Gram and mixed-history experiments are outside these numbers.

**Keep one shared derivation and expose separate arithmetic and geometry results.** Scalar operations already appear in the proof of selection. The proof grows substantially when it has to justify a productive comparison on the occupied rows. It deserves a named place on the main line.

## What counts as the main line?

I measured two targets. The first identifies the equation and the result of observing the system again. The second also requires existence, both recorded faces, and continued full evaluation. Each count is the union of the proof dependencies of the listed results, including the results themselves. These are the dependencies of existing proofs. Shorter proofs might exist.

| Target | Declarations | Theorems |
|---|---:|---:|
| Selection and return | 2,824 | 2,266 |
| Selection and a constructed example | 5,007 | 3,857 |
| Selection, example, arithmetic and measurements | 5,026 | 3,874 |
| Selection, example, recorded closure and repeated full evaluation | 10,670 | 8,346 |
| Selection, both extensions, both examples, record and iteration | 12,915 | 10,181 |
| All 2,208 explicitly selected names and their dependencies | 15,054 | 11,665 |
| Complete replay, including the rest of the predecessor archive | 17,000 | 13,312 |

The [selection result](../signed/SignedExactPowers.lean#L156) fixes the scales at the common unit and exponents at three in the tested family. It also characterizes every observed pair entry by entry at that mark. This uniqueness is relative to the admitted data. It does not identify all possible carriers.

### Selection and return

The first target combines four results. They give a short reading order for the paper.

1. [The criterion](../signed/SignedExactSelection.lean#L23) gives the two-way passage between the named datum and the existence of a solution pair with a distinguished scalar axis.
2. [Joint selection](../signed/SignedExactPowers.lean#L156) uses both placements and the same scale. It recovers the common operations and fixes the ordered observations.
3. [One scale relation](../signed/next/SignedExactSentence.lean#L143) expresses both readings through \(a=b(1+z)^3\). The reciprocal reading reverses the action at the opposite pairing and treats its exceptional value explicitly.
4. [Restart](../signed/next/SignedExactSentence.lean#L194) shows that rereading the contact relation and unit on either side recovers the datum and the same pair through every finite succession of these observations.

This target uses 2,786 archived declarations plus 38 additions. The additions comprise 34 explicitly named results in nine local files and four implicit declarations. In [the local file map](local-modules.tsv), filter the `selection` column for positive counts to find the nine. They contain 1,352 physical lines, including other theorems. Their transitive local imports reach 295 files, including the starting modules. That is the largest opportunity to simplify the source organization. The nine files alone cannot build the result.

### Existence and full evaluation

[The constructed example](../signed/next/SignedExactSentence.lean#L246) supplies precisely the right side of the criterion without an input hypothesis. The proof for arbitrary admitted data does not need this example. The example has its own geometric construction and uses [the combined report](../signed/SignedReport.lean#L387).

Recovering the same pair on reobservation and running a productive full comparison are different claims. [The productive-reply test](../fold/FoldClosure.lean#L31) explains the distinction. Multiple names for one transverse row can prevent a productive reply on the original names. [Passing to occupied rows](../fold/FoldClosure.lean#L54) carries every comparison on both faces across the same map.

* [Recorded closure](../fold/FoldClosure.lean#L74) takes 9,696 declarations. Its reverse implication only reads the selected side, fixed table and trial. Its forward implication includes the geometric report.
* [Iteration](../fold/FoldHistory.lean#L71) takes 9,235 declarations. It proves both agreement and the availability of a next full reply after every finite evaluation on occupied rows. Together these two results use 9,706 declarations.
* [The productive model](../fold/FoldClosure.lean#L108) exhibits an actual full reply on one carrier. Keep it separate from the universal criterion and from the shorter example.

## Where to put new work

These are proposed module boundaries within one development. The table describes logical roles. Some existing files span several roles.

| Module | Keep here | Public result |
|---|---|---|
| Shared foundation | Incidence, rows, actions, coordinates, sum, product, inverse, conjugation | [Criterion](../signed/SignedExactSelection.lean#L23) |
| Selection | Both table equations, common unit, scale and exponent, restart | [Joint selection](../signed/SignedExactPowers.lean#L156) and [restart](../signed/next/SignedExactSentence.lean#L194) |
| Arithmetic | Uniqueness of scalar outputs, differences, powers, bit operations | [Arithmetic from the datum](../signed/SignedExactBits.lean#L204) |
| Geometry | Signed pairings, point quadrance, line spread, allowed domains | [Measurements from the datum](../signed/SignedExactGeometry.lean#L158) |
| Recording and return | Fixed tables, representatives, admission, repeatable full replies | [Record](../fold/FoldClosure.lean#L74) and [cycle](../fold/FoldHistory.lean#L71) |
| Models and joint conclusions | Constructed witnesses and results requiring the same pair across branches | [Common model](../signed/SignedExactCommon.lean#L33) |
| Logic and proof search | Represented truth, finite tests, and separate completeness questions | [Truth](../signed/SignedExactTruth.lean#L91) and [search criterion](../fold/FoldReturn.lean#L62) |

**Arithmetic and geometry share 2,667 declarations.** All of those occur in the selection target. The arithmetic theorem uses 2,716 declarations and adds six beyond selection. Five are named theorems and one is generated. The geometry theorem uses 2,871 and adds 183, of which 151 are theorems. Those two additions are disjoint. The six therefore measure the extra work to expose the arithmetic theorem once selection is in hand. They do not measure the work of constructing arithmetic from scratch.

For joint conclusions, open the solution once and pass the same witnesses to each branch. Proving two independent existential statements can leave their witnesses unrelated. Keep the arithmetic proof-search machinery out of the scalar operations module. [The search criterion](../fold/FoldReturn.lean#L62) and its variants characterize completeness. An equivalence does not by itself supply either side.

## What to retire, consolidate or preserve

| Finding | Disposition |
|---|---|
| [hs_literal_solution](../signed/SignedFace.lean#L39) and [hs_exact_return_iff](../signed/SignedExactSelection.lean#L107) prove the same equivalence | Keep both names. Three declarations directly use the first and one uses the second. The trial reuses the first proof. |
| Geometry imports the bit operations file | Move that import to the common result. None of the seven geometry declarations uses a bit-file declaration. The common file uses five directly. |
| 1,946 archived declarations outside the dependencies of the 2,208 selected names | Candidates for a smaller replay. They include 1,647 theorems. All are still included in the full recording check. Removing them would change its scope. |
| 805 selected names outside the nine result groups in this audit | Other results, including alternative criteria, probes and negative examples. They have their own verification targets. An unreferenced public conclusion can be valuable. |
| Historical bridge and demonstration | Keep out of the current proof path. Preserve the [source check](../check_source.py#L44) and the [legacy input used to construct SearchCore](../core/prepare.py#L114). |
| Older bridge and sentence receipts | Superseded for reporting the current total. Still needed by [sentence](../paths/sentence.py#L109) and [reflection](../paths/reflection.py#L273) regression checks. |
| 15 files in `prior/` match the predecessor byte for byte | Preserve the pinned copies for now. [Isolation](../isolated.py#L53) and [replay](../replay.py#L58) read those inputs. |
| Old growth example | Keep as a [negative admission test](../fold/FoldHistory.lean#L96). It shows why retaining and extending rows alone is insufficient. |
| [Fold documentation](../fold/README.md#L281) says 25 modules | The checkpoint contains 29 fold modules with 115 named theorems. Use the generated inventory for counts. |

I found no files safe to delete outright on this evidence. Of the 353 local files with directly mapped named declarations, 110 contribute no named declaration to these nine result groups, and 92 mix results inside and outside the groups. Classify individual results before moving whole files.

## Size and duplication

| Scope at the checkpoint | Files | Physical lines |
|---|---:|---:|
| All Lean files under `concise-ch2-cp2` | 24,707 | 5,173,743 |
| Same tree with byte-identical Lean files counted once | 9,019 | 1,196,896 |
| This package, including copies and demonstration files | 369 | 47,457 |
| Local modules with directly mapped names | 353 | 43,943 |
| Comparison used only through an excerpt | 1 | 46 |
| Pinned Lean inputs, assembled copies and legacy demos | 15 | 3,468 |
| Python and shell scripts in the package | 65 | 10,355 |
| Include fragments in the package | 7 | 738 |

The outer tree includes many overlapping snapshots. A file with a changed comment counts as distinct. The package itself contains no byte-identical Lean files. The only identical pair across all its files is the two copies of `forbidden.txt`. All line counts include comments and blank lines.

## Isolated cleanup trial

The [three-file patch](cleanup.patch) was tested on a disposable copy of the checkpoint. It leaves the proof of the equivalence in `SignedFace`, uses it in `SignedExactSelection`, imports selection in `SignedExactGeometry`, and imports both geometry and bits in `SignedExactCommon`. In the trial, the verifier elaborated geometry before the bit operations. The local geometry import closure fell from 268 files to 266.

One guarded worker replayed 17,000 declarations and 122 further generated recursors from an empty kernel at trust level zero. All 13,312 theorem recordings and both readings passed, with no axioms or quotient primitives. Peak resident memory was 1,415.8 MiB. The before and after inventories had identical names and binder records. Only the direct dependency list of `hs_exact_return_iff` changed. The assembled input SHA-256 was `739522902330a3b10dc20c5ae195a355ffce93c81e5768f6fe7ebe9fffb9d99c`.

The standalone verifier strips imports before elaboration. This verifies the proof terms and the new order. Per-file imports still need an ordinary module build. Line-based inventories and verification receipts would also need regeneration on adoption. The patch is a review artifact. It has not been applied to the working source or pushed.

## Reading and checking the inventory

Run `python3 -B architecture/audit.py` from the package directory. It reads Git objects at the pinned commit, even if the working files have moved on. It never starts Lean. The optional `--write` regenerates the six tables.

* [Results](results.tsv) gives the exact entry names and transitive counts. Counts include definitions, constructors, recursors and proof dependencies. Overlapping rows must not be summed.
* [Local modules](local-modules.tsv) maps every Lean file here. Import counts follow local import names and include the file itself. Result columns count explicitly inventoried names in each file.
* [Selected names](roots.tsv) lists the 2,208 named declarations, source lines, direct users and group membership. There are 2,153 local names, 17 archived prelude names, 24 earlier finite rules and 14 names from the assembled comparison excerpt. The 17 prelude line numbers refer to the assembled standalone file.
* [Replay modules](modules.tsv) counts the entire graph by recorded source module. The implicit bucket includes generated and other unnamed providers. The archive-only column counts entries outside the selected dependency closure.
* [Size](sizes.tsv) counts physical files and lines. [Copies](copies.tsv) shows exact matches elsewhere under the concise tree, with one example per matching package file.

The authoritative evidence for the graph is the pinned [predecessor archive](../../work-intrinsic-return-row-orbit/audit.json.gz) and the [fold receipt](../signed/standalone/fold-receipt.json) at the checkpoint. The audit joins their direct dependencies and reconciles the selected closure and theorem counts. Later local experiments may have newer receipts.
