# Independent check of the two polarities

Use a trusted copy with the exact Lean build in `compiler.txt` and Python's standard library. Run in the extracted directory.

```sh
ulimit -s 65520
python3 -B run.py /absolute/path/to/lean
```

The runner reads native proof data, compares the stored input with the literal source, and rebuilds the dependency graph from an empty Lean kernel environment at trust level zero. It checks the graph, tests rejection of a corrupted theorem and applies the arbitrary recording rule to each theorem, including the rule itself. The submitted declarations exclude Nat, Bool, model constructions, Mathlib, axioms and quotient primitives. The checker uses ordinary Lean infrastructure outside that proof graph.

The original statement is in `source/ReturnSingleInput.lean`. All root types appear in `statements.txt`. The local source modules under `source/` are included for reading. They require earlier project objects to recompile. Those objects are unnecessary for the replay.

* `ReturnUnitCenterBase.lean` and `ReturnUnitOpposite.lean` define the transformation on contact relations using the symmetries of the entire relation.
* `ReturnUnitDual.lean` proves the opposite is distinct, has exactly the same symmetries, and returns the original relation on the second application. For a fixed unit and ordered solution tables, only these two contact relations work up to pointwise agreement.
* `ReturnUnitSynthesis.lean` and `ReturnUnitSpread.lean` connect the signed forms to the two original readings, quadrance and polar-line spread.

These conclusions start with the geometric sentence on a binary relation. They describe what can be recovered from a relation satisfying that sentence. Uniqueness of a completed ambient field and derivation of the full geometric sentence from a weaker reproduction principle remain open. Recording preserves an already proved statement, including its premises.
