# A projective criterion for recovering arithmetic

This is a separate Lean development extending the [intrinsic limits copy](../work-native-intrinsic-limits/README.md).
Start with the [mathematical note](projective-basis.md). The entry point is
[NativeBasisDual.lean](NativeBasisDual.lean). The main namespace is
`Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis`.

**Main result.** Under the geometric conditions, a test on a single
column of compact quadrance or spread is equivalent to three-coordinate
anisotropy together with closure of the norm image under addition.
It gives the two measurements everywhere on the compact side and
recovers the arithmetic graphs from their values. This route uses
neither a convergence assumption nor a supplied scalar system.

| Question | Lean proof |
| --- | --- |
| Why do origin readings identify equal diagonal values? | [reading_radius](NativeBasisRadius.lean) |
| How does the test rule out self-incidence? | [clean_of_column](NativeBasisClean.lean) |
| Is the column criterion necessary as well as sufficient? | [column_exact](NativeBasisDefinite.lean) |
| Where are the arithmetic and inverse laws recovered? | [bootstrap and from_column](NativeBasisArithmetic.lean) |
| Which geometric tests recover the initial rows? | [rows_iff](NativeBasisCriteria.lean) |
| What does one untagged measurement determine? | [recognition](NativeBasisMeasure.lean) and [Measured.solution](NativeBasisDual.lean) |
| When do incomplete observations have a unique extension? | [extend and unique_channel](NativeBasisSparse.lean) |
| Which statements are carried back into the solution? | [BasisReport](NativeBasisReport.lean), [supported_basis](NativeBasisSolution.lean) and [CenteredTable.solution](NativeBasisDual.lean) |

## Verification

[theorems.json](theorems.json) records the elaborated statements and
axiom dependencies of all 268 explicit theorems. [boundary.json](boundary.json)
checks proof dependencies. [foundation-progress.json](foundation-progress.json)
records the remaining premises. All 444 owned declarations have empty
axiom reports. The mathematical imports contain neither Mathlib nor Drk.
The two independent inspection programs use Lean's metaprogramming API.

Run these commands here on the recorded host with the preceding copies present.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The last command strictly recompiles all 38 new mathematical modules
in a fresh directory using pinned earlier artifacts. It compares the
declaration inventories and all four kernel replays with the recorded
results. The full replay submits 4,485 declarations to an empty kernel
environment and generates 111 additional recursors. The audit concerns
these proofs. The global foundation and selection problems remain open.
