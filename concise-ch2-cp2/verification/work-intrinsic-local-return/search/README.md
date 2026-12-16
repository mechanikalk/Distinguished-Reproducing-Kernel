# Geometric criterion for the two historical completeness statements

The main result is [scGeo_model](Search.txt#L239). It constructs a returning table with whole comparison, unique range and the signed history. On its generated flag plane, each of the two completeness statements from `Concise.ConstructiveScope` is equivalent to one restricted geometric condition, [scGeo_closes](Search.txt#L184). This equivalence holds for every environment of number registers.

**Open.** The model theorem proves the equivalences. It leaves the geometric condition open. It therefore supplies neither of the two old proofs outright. The geometric condition still refers to the historical formula syntax and checker. It is not an intrinsic selection of the complex numbers.

## What the limit test measures

For a closed supported formula, run the Boolean trace-proof checker at each natural code. Use the reciprocal readings encoded by `⟨1,0,refined (stopAt bits n)⟩`. A successful check freezes the sequence at the first accepted code. If every check fails the reciprocals keep decreasing.

* [scGeo_arrives](Search.txt#L23) proves that one successful check supplies an actual nonzero radial limit. The converse uses the geometric gap at a nonzero radius, via the earlier `Release.frozen_witness`.
* [scGeo_zero_iff](Search.txt#L141) proves that an origin limit exists exactly when all codes fail. The proof separates two putative limits by taking a single late sample inside both prescribed neighborhoods.
* [scGeo_closes](Search.txt#L184) asks for a radial limit whenever a sampled fast graph of these checker readings cannot have an origin limit. It ranges only over closed supported checker inputs. The conclusion asks only for a point and its geometric convergence and radiality.
* [scGeo_closure](Search.txt#L190) and [scGeo_limits](Search.txt#L222) identify this condition with double-negation elimination for existence of a live endpoint on these streams. [scGeo_complete](Search.txt#L107) and [scGeo_derivation](Search.txt#L122) identify the same condition with the two historical schemas.

The general flag-plane results use `ReturnsAt`, `Range.Unique` and a generator. The signed history supplies a generator by [scGeo_generator](Search.txt#L87). [scGeo_under_repeat](Search.txt#L131) proves the closed Boolean-guarded completeness schema under `Repeat.Law` and unique range. The explicit model in this supplement refutes both `Repeat.Law` and `Flow.ClosedTable`, so this stronger route cannot be applied to that model.

## What the finite decision gives

[scGeo_decide](Search.txt#L299) works at any inclusive proof-code bound, including zero. The finite computation is `bits (stopAt bits k)`. A positive result gives the code, a decoded proof tree and a successful inference, together with a nonzero radial endpoint of the stream cut off after code `k`. A negative result excludes every code through `k` and the live endpoint of that capped stream. The bound applies to proof codes. It places no restriction on formula depth and supplies no bound on the first proof of an arbitrary true input.

## Verification and imports

This directory is isolated from the native entrypoint. [Search.txt](Search.txt) is Lean source appended to the archived `replace/Scope.lean` in the [combined input](search-input.txt). Elaboration reads the historical libraries. The [audit](search-audit.json) records all 20 source declarations, including 15 theorem roots, with their types and empty axiom lists. The field-independent roots other than `scGeo_model` use 5,561 declarations. The full root closure uses 14,405. In the report these sets are called `general` and `legacy` respectively.

The transitive library inventory includes 203 Drk declarations, four Batteries declarations and five Mathlib declarations. The Mathlib entries are `Function.update`, `Function.update_of_ne`, `Function.update_self`, `Nat.pair` and `Nat.unpair`. Every external type is recorded in `external`. The audit excludes the old axiom-dependent proofs.

With the membership rules included, Lean checked 14,518 submitted declarations, including 10,536 theorems, starting with an empty kernel environment at trust level zero. It generated 269 additional recursors, checked 14,787 declarations in total and rejected a corrupted proof. The [log](search-replay.log) records the three membership passes on all 10,536 theorem proofs. Membership uses each proved theorem as an argument. It does not remove hypotheses from that theorem.

Run `python3 -B check_search.py` after extraction with the pinned `../MotionFrame.zip` alongside this directory. The offline check reconstructs the input and validates the saved evidence. Run `python3 -B replay_search.py` from this directory on the original workspace to re-elaborate and replay from an empty environment with the installed Lean 4.29.1 toolchain and existing compiled libraries. The replay checks the historical source pins and compares the saved records byte for byte.
