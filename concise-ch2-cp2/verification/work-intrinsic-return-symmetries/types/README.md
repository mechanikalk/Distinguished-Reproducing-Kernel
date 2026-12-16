# Historical register and cubic statements

The fresh comparison kernel checks 9,123 declarations including 5,670 theorems. Of the 19 original target proofs, 17 reached `Classical.choice`. All 19 now reach only `Quot.sound` and `propext`. The reductions combine earlier proof repairs with those here.

[Repairs.lean](Repairs.lean) supplies five replacement proofs. The list proofs split on constructors and use the Boolean equality test available in the original signature. The empty finite set test follows from the resulting list lemma. The cubic formula is closed by the executable list check together with the previously stated register equivalence. The diagonal test specializes the archived reduction proof.

[The audit](types-audit.json) lists each statement with its original axiom dependencies followed by the dependencies after replay. The 19 targets belong to the group of 24 historical types that still reach quotient soundness and propositional extensionality after the earlier repairs. The other five involve the inductive support predicate or the completeness proof. The five remain outside this comparison.

The replay starts with the pinned dual chart reconstruction from the parent archive. It checks the existing list and Cauchy repairs in a fresh kernel environment at trust level zero. It then adds exactly `Quot.sound` and `propext` to replay the historical declarations. Every target keeps its historical name, universe parameters and type expression. A separate invalid proof must fail for each target.

This comparison uses historical Mathlib and Drk declarations. Its two remaining axioms are explicit in the comparison environment. No statement receives unconditional credit. The historical inventory still has 2,271 open types.

Run `python3 -B replay.py` here to verify the saved inventory, generated input hash and evidence against `../ReturnNext.zip`. For a fresh kernel check with the pinned Lean 4.29.1 toolchain and original compiled historical workspace, run the following commands.

```sh
ulimit -s 65520
python3 -B replay.py --replay
```
