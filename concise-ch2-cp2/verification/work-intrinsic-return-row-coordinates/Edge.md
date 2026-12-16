# Recovering the common phase

Run `python3 -B run.py /absolute/path/to/lean` with the build in compiler.txt. This replays the packed proofs in a fresh kernel and checks the saved dependency graph. The source files are excerpts from the project. The runner uses only the packed declarations and the stock Lean build.

The sentence in CoordInput.lean supplies a label p shared across destinations. For each destination it uses a pair H,J and a separate pair V,W on the full contact relation. Writing A and B for the respective squares of H and J, the tests require b = B e, c = A b and d = A p, with V taking b to p and c to d, while W takes d away from the row of e. This notation indicates relational steps. Representatives need not be unique.

The theorem ce_restore constructs a common distinguishing motion and the cyclic paths. Its proof works before recovering arithmetic, with no choice of representatives. This archive includes the forward implication and the standalone input comparison. The reverse implication is checked in Selection.zip in the full release.
