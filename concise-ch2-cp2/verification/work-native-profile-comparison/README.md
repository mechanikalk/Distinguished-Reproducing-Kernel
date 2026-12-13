# Returning the justifications of recovery

[The main proof](NativeProfileSolution.lean) uses the initial table and
the three backward implications at addresses 15, 1 and 14 from the
[preceding development](../work-native-axis-lookup/README.md). It recovers
the original membership statement, an inhabited supported interpretation,
the equation for repairing each reading, and an accepted script for every
verification stage. On this fixed marked geometry, every inhabited
supported interpretation agrees with it pointwise. The converse recovers
the three implications from the returned row equations at the first stage.

## Which propositions can be put back?

Let `P n` be an extra proposition to read at certificate address `20 + n`.
[Attach](NativeProfileReturn.lean) keeps the old reading and includes
`P n` whenever the point names that address. `Preserves` says every manual
valid for the earlier interpretation remains valid for the enlarged one.
For a fixed marked relation, [criterion](NativeProfileReturn.lean) proves

```text
Preserves P  ↔  (Three → ∀ n, P n)
             ↔  (∀ x, Attach P x ↔ Strengthened x).
```

* Given a proof from the joint conditions, a true old certificate already
  recovers those conditions. This gives the new claim at that address.
* Conversely, assume the manual remains valid. Run the old scripts in
  order. At stage n, `earlier_stage` proves that any certificate in the
  input has index strictly below n. The enlarged model and soundness give
  the output. Reading it yields `P n`. Induction gives the whole family.

This is a necessary and sufficient condition, including when the joint
conditions are unrealized. For instance, inserting false at every stage
preserves the manuals exactly when the joint conditions are impossible.
Whenever the conditions are realized, the test excludes that insertion.

[Iteration](NativeProfileIteration.lean) carries the proof of the rule,
its application, and preservation of readings, models and support into
the next depth. `depths_iff` proves that asking for **all finite depths
together** requires exactly the original preservation condition.
[family_closed](NativeProfileSolution.lean) then shows that also requiring
the justification of that entire family leaves the result unchanged.
It uses the first depth to recover preservation of the base claims.
This avoids a definition that depends on its own truth.

The application uses [Results](NativeProfileResults.lean) at each stage.
The original twenty readings are unchanged on a frame by
`checked_original`. The proof of `replay` applies `accepted_output` to
the enlarged model and the actual input word. It extracts the geometric
consequences, the verification of each depth and the verification of the
whole family from the output. This is a semantic enrichment of existing
point addresses. It does not encode every Lean proof term as an instruction.

## What the geometric readings now include

1. [Scalar tests](NativeProfileSeparate.lean) distinguish radial points.
   Each question uses two finite Gaussian drawings. The full profile uses
   all such questions, including tests at an incident radial point. The
   two coordinate profiles identify exactly an [incidence row](NativeProfileRows.lean).
   Fixing the two pencil marks leaves [two actions](NativeProfileOrientation.lean)
   on radial points and rows. The identity and reflection have distinct
   images of the imaginary mark. The reflection is obtained from the
   joint conditions.
2. The graph of [xy + x](NativeProfileArithmetic.lean) suffices to
   preserve addition and multiplication for a total radial relation
   respecting zero and the unit. Taking x equal to one gives successor.
   Shifting the second input by a predecessor recovers multiplication.
   Division by a nonzero summand recovers addition, with zero handled
   separately. These are geometric graphs from the preceding work.
3. [comparison_iff](NativeProfileComparison.lean) equates the existence
   of a marked incidence correspondence with equality of the realized
   triples of profiles for that graph. All such correspondences agree
   on rows. A single inclusion already [transports integer tests](NativeProfileInteger.lean)
   and [rapid convergence](NativeProfileSequence.lean) for linked streams.
   [The reverse inclusion](NativeProfileOnto.lean) is equivalent to
   covering the reached target coordinates. [Uniform](NativeProfileUniform.lean)
   suffices to get that inclusion by assembling streams of uniquely
   determined drawings. Finite prefixes exist, agree and extend.
   Obtaining a family of prefixes for all lengths at once remains open.
4. With stable equality on both carriers, [function_iff](NativeProfileFunction.lean)
   reduces the earlier marked isomorphism conclusion to the same table
   plus existence of a selector unique as a function. Pointwise agreement
   is proved separately. The construction does not assume unrestricted
   choice or function extensionality.
5. [The metric test](NativeProfilePath.lean) reduces a self-incidence to
   a zero of `1 + N(u) + N(uv)` for two coordinates reached by rapid
   drawings. Each [finite prefix](NativeProfileBoundFinite.lean) admits
   coherent bounded reciprocal drawings. A [synchronized rapid drawing](NativeProfileBoundRapid.lean)
   yields a two-sided inverse at the limit. [Obstruction](NativeProfileMetric.lean)
   includes a zero, finite coverage and failure of synchronization.
   Row metric laws are equivalent to absence of this obstruction.
   For point metric laws stable equality is additionally necessary and
   sufficient. The conditional anisotropy proof uses `WeakLifts`, the
   double negation of rapid lift existence for each reached pair.
   The finite-prefix theorem leaves this sufficient condition open.

## Audit and limits

[The theorem index](theorems.json) has 197 explicitly written theorems,
including nine private ones. [The ownership audit](core-owners.json)
finds 319 declarations across 35 new mathematical modules. Every one has
an empty axiom list. The native entry point imports neither Mathlib nor
Drk. Earlier modules contain four global theorems with dependencies on
`propext`, `Classical.choice` and `Quot.sound`. The [boundary audit](boundary.json)
checks that no public proof here uses any of those four. It also records
the older finite checker dependencies. In particular, the eight geometric
comparison roots use [Three.ground](../work-native-intrinsic-recovery/NativeLocalDirect.lean)
and its checks of the three conditional repairs. They do not use the later
axis checker or the model construction.

[Kernel replay](kernel-replay.json) starts with no prior declarations
or imports and trust level zero. Eight comparison proofs use 781 submitted
declarations and 28 additional recursors. All 188 public roots together
use 2,106 submitted declarations and 53 additional recursors. That run
also reaches every private source theorem. The kernel checks the supplied
terms using its built-in typing and computation rules. Natural indices,
lists and natural addition occur in the full development.

[The scope report](foundation-progress.json) distinguishes the proved
closure of the readings from realization of the joint conditions,
comparison of arbitrary realizations and global metric positivity.
Recovering a proposition conditionally does not establish its premise.

Run the following in this directory with the recorded compiler.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The rebuild compiles the 35 new modules in an empty directory using
recorded earlier dependencies. It reproduces the inventory and both
kernel runs. The checkpoint pins the earlier evidence, source reviews,
compiler inputs and results.
