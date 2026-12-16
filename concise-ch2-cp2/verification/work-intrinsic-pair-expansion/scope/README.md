# Completeness on finite rows and the remaining search

The [Lean source](Finite.txt) uses the historical arithmetic terms, formulas, semantics and inference checker. It gives constructive proofs on a syntactic fragment and an exact reduction for the full historical statements. The original Lean files and their proofs are unchanged.

## What is settled

* [scFin_Row](Finite.txt#L119) admits equations, disequations, the supported non-strict inequality, conjunction, disjunction, bounded universal tests and guarded existentials. An existential guard has the form `∃ i, i ≤ bound ∧ row`, encoded by the existing negative strict comparison. Each bound may contain outer registers. The guards enforce freshness of the comparison register and independence from the register being bounded. Alternation and nesting are unrestricted.
* [scFin_eval](Finite.txt#L103) computes a Boolean by evaluating terms and scanning finite numerical ranges, including their upper endpoints. Its correctness theorem requires a finite-row certificate. For closed finite rows, [scFin_check](Finite.txt#L403) proves that this Boolean decides whether any natural number encodes a proof accepted by the old checker. There is no proof-code cutoff.
* [scFin_Wide](Finite.txt#L244) additionally allows arbitrary positive unbounded existentials outside bounded universal rows. [scFin_derivation](Finite.txt#L321) and [scFin_complete](Finite.txt#L396) construct a trace for every true closed formula of that shape. The original truth hypothesis supplies the outer witnesses. The evaluator recovers positive truth of each substituted bounded row from the double negation furnished by the historical semantics. The wider theorem does not decide truth of arbitrary unbounded existentials.

## Exact reduction for unrestricted inputs

For any fixed environment of number registers the following statements are equivalent in these proofs.

1. Either of the two full schemas in `Concise.ConstructiveScope`, named `derivation` and `complete`.
2. [scFin_zero_iff](Finite.txt#L706) restricts completeness to formulas of the shape `∀ x ≤ 0, ∃ j, row(j)`. The row is finite and has no free register except possibly `j`. The zero wrapper is the historical negated-counterexample syntax. Its truth only gives double-negated truth of the existential.
3. [scFin_exact](Finite.txt#L674) and [scFin_exact_complete](Finite.txt#L699) restrict double-negation elimination to existence of one natural number passing that finite Boolean calculation.
4. [scFin_threshold_iff](Finite.txt#L803) further restricts the test to a nondecreasing one. If it cannot be false at every natural input, there must be a threshold from which all tests pass.
5. [scFin_uniform_iff](Finite.txt#L743) asks for a common numerical ceiling on positive existential choices of a true closed supported formula. All sufficiently large ceilings must make the finite cut succeed.

The reduction uses [scFin_cut](Finite.txt#L414) to place a common bound on positive existential witnesses while preserving the original limits on universal rows. For conjunction and finite universal ranges the proof combines eventual bounds for all branches. The proof of [scFin_compile](Finite.txt#L653) places the common ceiling in a single fresh register and proves that substitution yields the original finite cut. Increasing the ceiling preserves success. This works even when the original bounds depend on earlier witnesses.

**Open.** The threshold principle in item 4 has not been proved. The reductions do not establish that it is independent of the kernel. [scFin_delayed](Finite.txt#L841) realizes every desired first successful index by a finite comparison, ruling out one constant cutoff for all input rows. This leaves open bounds depending on the input and other constructive ways of recovering the witness.

## Replay

From this directory run `python3 -B check_scope.py` with `../LocalReturn.zip` present. This offline check reconstructs the [submitted input](scope-input.txt) from the pinned archive, validates recorded hashes and checks the [inventory](scope-audit.json) and [log](scope-replay.log). The pinned archive contains the earlier MotionFrame and PairedRecovery archives. The historical scope lemmas are loaded from the archived replacement source.

On the original workspace, `python3 -B replay_scope.py` elaborates and checks the proofs again with the installed Lean 4.29.1 and existing compiled libraries. The supplement is isolated from the native entrypoint. Elaboration retains the historical imports. The direct dependency set contains 1,035 declarations, without field-model suppliers. The library inventory includes 203 Drk, four Batteries and five Mathlib declarations. The latter are `Function.update`, `Function.update_self`, `Function.update_of_ne`, `Nat.pair` and `Nat.unpair`.

All 41 named declarations, comprising 33 theorems, six definitions and two inductive predicates, have empty axiom lists. Including the membership rules, the empty-environment replay at trust zero submitted 5,723 declarations containing 3,922 theorems. The kernel generated 110 additional recursors, checked 5,833 declarations and rejected a corrupted proof. The three membership passes cover each theorem in that dependency closure and apply to its full statement with hypotheses.
