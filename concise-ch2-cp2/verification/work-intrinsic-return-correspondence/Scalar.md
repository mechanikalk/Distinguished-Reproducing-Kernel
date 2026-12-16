# Independent scalar comparison

This package checks two theorems, `cor_from_return` and `cor_two_inputs`. The literal statement of the input is at the top of `Check.lean`. The exact theorem types are in `statements.txt`. The local source modules are included under `source/` for reading. Recompiling them also requires the earlier Lean sources and build. The term replay runs independently.

Give either input as a binary contact relation satisfying that proposition. Each has a recovered chart, with zero, unit, addition and multiplication. On its fixed axis, consider exactly the values generated from zero and the unit by addition, negation, multiplication, inversion where defined and nonnegative square roots. There is one arithmetic comparison, up to pointwise agreement, between these generated parts. It preserves and reflects incidence and order. This leaves open what forces the input conditions and how to select a completed scalar domain.

Use the exact stock Lean build in `compiler.txt` for this native data. As with any native proof file, only run from a trusted copy.

```sh
ulimit -s 65520
python3 -B run.py /absolute/path/to/lean
```

The runner checks the manifest, clears project search paths, and starts Lean in an empty directory containing only the extracted proof data. Its checker uses Lean's metaprogramming library. It freshly elaborates the input and compares its type and full body. It constructs an empty kernel environment at trust level zero and submits only 1,833 declarations, including 1,460 theorem proofs. It checks each reconstructed declaration, checks the graph, and requires rejection of a corrupted proof.

The submitted terms exclude axioms, quotient primitives, partial and unsafe declarations, Mathlib, field models, `Nat`, and `Bool`. The checker's own implementation uses ordinary programming data types. The proof is relative to Lean's logical rules and checker. Neither the consistency of those rules nor the existence of a model is a conclusion of this small package. The full development includes a separate model construction.
