# Historical theorem supplement

This separate audit permits the old `Concise` import, which loads Mathlib and Drk. It deliberately keeps those dependencies outside the primary proof replay.

[All 320 original theorem signatures](legacy-history.json) were independently reproduced using the original formatting and `#check` commands. The selected declarations come from report 0. Their earlier axiom lists were empty and the primary historical scan could not locate them in its import set.

The 320 roots require 2,293 distinct declarations, including 814 proofs. The [external inventory](legacy-external.md) identifies all 256 declarations owned by Mathlib and Drk. [The audit JSON](legacy-audit.json) includes their types in `external`, a list of the selected roots in `rows`, their dependency names in `legacy` and the larger proof set including recording support in `entries`.

| Library | Definitions | Theorems | Inductives | Constructors | Recursors | Total |
|---|---:|---:|---:|---:|---:|---:|
| Mathlib | 18 | 18 | 7 | 7 | 0 | 50 |
| Drk | 79 | 85 | 5 | 31 | 6 | 206 |

The [checked input](legacy-input.txt) uses private aliases to materialize equation lemmas. No alias is submitted. The kernel started with no imports or declarations at trust level zero. It checked 6,976 submitted declarations including 4,311 proofs and regenerated another 139 recursors. All three recording passes succeeded for every proof, including the 320 historical statements. The kernel rejected the deliberately corrupted control. Statements with hypotheses retain them in the recording. The counts overlap earlier audits.

The dependency list is axiom-free in this replay. It still contains Mathlib and Drk terms. This result makes no claim about the other statements from the original project whose archived proofs used axioms.

Run `python3 -B check_legacy.py` for the offline integrity check. For a new replay in the original verification layout with the pinned compiled dependencies available, run

```sh
ulimit -s 65520
python3 -B replay_legacy.py
```

Both the signature scan and the kernel audit run from standard input without building or editing upstream modules.
