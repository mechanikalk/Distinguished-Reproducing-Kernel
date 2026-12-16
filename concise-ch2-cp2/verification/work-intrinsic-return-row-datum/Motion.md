# One phase reads every paired motion

This archive isolates the proof of `rw_motion` from the single binary contact condition `Concise.ContactInput.rows`. See `source/ReturnRowInput.lean` for the complete hypothesis and `statements.txt` for the exact conclusion.

The hypothesis tests a single chosen phase and one repetition path per eligible axis destination. The proof promotes preservation of contacts in one direction to an equivalence, then proves the cyclic reading for every eligible pair. Duplicate names are allowed. Neither unique axis names nor row codes occur among the dependencies. The logical formula for the input has no equality symbol. The proof can still use Lean equality.

Unpack a trusted copy. Run `python3 -B run.py /absolute/path/to/lean` with the build in `compiler.txt`. The script compares the freshly elaborated input with the stored definition, checks the transitive dependencies in an empty kernel at trust level zero, verifies the dependency graph and rejects a damaged proof. The included source files aid inspection. The proof data contain only declarations reached from this theorem. Compiling all source statements requires the larger project.
