# Check local repetition and the recovered operations

Use a trusted copy with the exact Lean build recorded in `compiler.txt`. From the extracted directory run

```sh
ulimit -s 65520
python3 -B run.py /absolute/path/to/lean
```

The runner checks the hashes and replays native proof terms at trust level zero in a fresh kernel environment. It also checks the dependency graph, compares both standalone definitions with their proof data, requires rejection of a corrupted proof, and applies the recording rule to the theorems. The admitted proof data exclude axiom declarations, quotient primitives, Mathlib, field models, Nat and Bool. The external checker uses ordinary Lean and Python.

Read `source/ReturnBareInput.lean` for the local condition and `source/ReturnSingleInput.lean` for the previous one. Their equivalence is in `source/ReturnBareLiteral.lean`. The fixed-witness theorem is in `source/ReturnBareMarked.lean`. The common arithmetic and symmetry theorem is in `source/ReturnBareRecovery.lean`. The root statements are in `statements.txt`. The included source modules support reading the development. Recompiling them requires earlier project objects, while proof replay runs without those objects.

The question addressed here is what follows on a given relation satisfying the local requirements. Those requirements still include geometric constraints. The larger package checks the independent existence and counterexample proofs. Recording a statement preserves its hypotheses.
