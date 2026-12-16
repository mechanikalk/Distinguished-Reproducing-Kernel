# Independent replay of the return proof

Use the Lean build in `compiler.txt` to read the native proof data. Run from a trusted copy.

```sh
ulimit -s 65520
python3 -B run.py /absolute/path/to/lean
```

The input is one proposition on a binary relation, written out in `source/ReturnSingleInput.lean`. The reduced proof graph excludes the constructed field, Mathlib, Nat, Bool, external axioms and quotient primitives. The driver uses ordinary Lean infrastructure to read the native data and perform the audit. Those tools are outside the reconstructed environment.

The kernel checks the declaration dependencies from an empty environment at trust level zero. It rejects a deliberately damaged theorem. It then checks a separate application of `pure_register` to every theorem with its original statement, including `pure_register` itself. Each such application takes any solution and any chain of records formed by repeatedly using either table. Its conclusion is the resulting proposition. The solution premise and the starting proof matter.

Read the exact types in `statements.txt`. Useful starting points in `source/` include

* `ReturnPureBack.lean` for the equivalence between the datum and existence of a solution on the original names, the same equivalence at a fixed unit and the logical strength of a recorded proposition.
* `ReturnPureClosure.lean` for the generated chart and its second closure.
* `ReturnPureNames.lean` for two distinct comparisons preserving both readings on the generated subsets of two inputs.
* `ReturnPureRecords.lean` and `ReturnPureSolution.lean` for arbitrary chains of records on a single pair of tables.

The original geometric conditions are still required. This package proves neither that every relation satisfies them nor that their only completion is the analytic complex plane. The independent construction of one witness is in the larger proof archive. Its field is absent here. Project imports in the included source modules are useful for reading the proof. Recompiling those sources requires their predecessors. The native proof replay needs only the stated Lean version and Python's standard library.
