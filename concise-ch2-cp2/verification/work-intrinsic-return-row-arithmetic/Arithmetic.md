# Arithmetic, geometry and exact table return

Read `source/ReturnRowInput.lean` for the mathematical hypothesis. `ah_arithmetic`, `ah_geometry`, `an_from_rows`, `ac_from_rows` and `au_return` each take just this row condition as a proof argument. The exported types are in `statements.txt`. Distinct names can represent one row.

The two tables are constructed from a single Hermitian pairing. We choose the exponent three and extend the reciprocal by zero at its pole. Decoding contacts from the appropriate face and evaluating the formulas again with the same marks gives back both ternary tables pointwise. The face depends on whether the unit contacts itself. `au_solution` checks the row witnesses on the decoded relation. `au_strength` retains the original proposition in the criterion for recording it.

Unpack a trusted copy and run `python3 -B run.py /absolute/path/to/lean` using the build in `compiler.txt`. The checker compares a fresh elaboration of the input with its stored body. It replays the abstract proof terms in an empty kernel at trust level zero, rejects a corrupted proof, and checks arbitrary finite recording chains for each theorem under `au_solution`. Models, historical comparisons and the comparison to the old chart are omitted. The source excerpts support inspection. Rebuilding the sources requires the upstream project.
