# The proof dependencies of five recovery results

Unpack this trusted archive and run `python3 -B run.py /absolute/path/to/lean` with the compiler identified in `compiler.txt`. The archive includes all dependencies for five statements. The checker elaborates three independent geometric input formulas, compares them with the stored declarations, replays the proofs at trust level zero, checks the dependency edges, and requires rejection of a corrupted proof. It needs no checkout or project modules.

* `op_recovery` takes the single condition in `source/ReturnOneInput.lean`. It gives the two solution tables, all the scalar laws listed there, and a simultaneous four-step motion.
* `op_solution` gives the exact equivalence to existence of solution tables for the specified input relation.
* `op_fold` gives registration of the condition, the equivalences and the recovery rule. Its proof uses `op_prior`, which converts the new condition to the earlier `datum` on the same Q.
* `mg_from_input` and `UnitExterior.exterior_from_return` use that earlier `datum`. They give the projective measurements and the polar-line construction.

See `statements.txt` for the full hypotheses and conclusions. `roots.tsv` counts each transitive proof graph and the union. The counts overlap. Files under `source/` are reading aids. This extract omits the constructed example and the tests of independence. The checker uses ordinary Lean and Python. The proof graph contains no axiom declarations, quotient primitives, Nat or Bool.
