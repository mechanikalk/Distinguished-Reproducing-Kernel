# Recovering the rules of recovery

This directory extends the independent native copy in `../work-native-polar-laws`.
The starting point is a marked incidence relation `Q` on a type `X` with three
points `e f i`. The parent development supplies the definitions of its point
diagrams and its twenty interpreted statements. The table covers a particular
geometric subsystem. The wider CH²/CP² project has more propositions.

[The entry point](NativePositiveSolution.lean) separates the conditional theorem
`feedback` from existence of a model and uniqueness up to a marked incidence
isomorphism. The latter two results use the previous model. No Mathlib or Drk
module occurs in the native audit.

## What forces the initial statements

[Pressure](NativePositivePressure.lean) is a conjunction of three implications.

1. A fork forces the marked pencil grid.
2. That grid excludes a box and supplies the point tests.
3. Excluding a box supplies the pencil moves, reflection and projection.

A box would give a fork, hence a grid, which excludes the box. The third
implication now yields the moves and hence the grid. This also recovers the
point tests. The row separation and sparse tests follow. The proof of
`Pressure.twenty` and the proof of `Pressure.valid` depend on neither
`LocalBook.Three` nor any declaration in `LocalCheck`. The converse gives
`pressure_iff`. This is a new presentation of the joint conditions. Their
derivation from a weaker, primitive physical datum remains open.

## Which rules come back

* [Signals](NativePositiveGate.lean) satisfy the point equation x² = x.
  Cancellation leaves the origin and the marked unit. The diagram xy + z = 1
  computes NAND on those two inputs. [Proof trees](NativePositiveLogic.lean)
  use an atomic conflict and four ways of reducing signed requests.
  Every formula has a proof or an assignment on points refuting it.
  [The rules themselves](NativePositiveRules.lean) have formulas validated
  by that calculus and by the point diagrams.
* [Saturation](NativePositiveSaturate.lean) constructs a successful replay or
  a Boolean counterassignment for any finite table and question.
  [The translation](NativePositiveCompile.lean) proves equivalence between a
  successful replay, entailment, provability of the translated consequence
  and forcing by all pin assignments. Soundness is reconstructed from the
  lookup and replay transitions. A correct implication for an instruction
  does not assert its premises.
* [A certificate](NativePositiveReflection.lean) asserts the geometric laws,
  the calculus and checker equivalences, exact support and the interpretation
  on points. [Stage zero](NativePositiveFold.lean) has twenty addresses.
  Stage one adds address 20 asserting the certificate for stage zero and an
  instruction with inputs 0 through 19. Its validity has a separate proof,
  `Adequate.extension_rule`. Stage two adds the certificate for the enlarged
  table at address 21. Every finite stage preserves the solution class.
  Deleting a conclusion from the inputs leaves a one-step repair. Deleting
  the instruction itself has a [countermodel](NativePositiveInfiniteControl.lean).
* [The union](NativePositiveUnion.lean) agrees with each finite stage below
  its address bound. [The countable equation](NativePositiveInfinite.lean)
  requires each value to be equivalent to support by some listed instruction.
  [The interpreted solution](NativePositiveFixed.lean) is equivalent to the
  original membership condition. Every address and every listed instruction
  has a finite witness, with the preceding stage's justification in the next
  stage. The new instructions only use earlier addresses. The original table
  can have cycles. This construction does not supply a proof from an empty
  list of premises or a single stage that verifies its own entire proof.

## Nonemptiness and the Lean boundary

Every constant proposition, including False, satisfies the abstract support
equation. At the geometric interpretation a fork forces separation through
the equation. Applying `force_separation` gives address zero, hence all the
others. All inhabited solutions agree pointwise up to logical equivalence.
This is conditional on the interpreted equation holding. It is different
from constructing a marked carrier or identifying two carriers.

[The three principles](NativePositivePrinciples.lean) are expressed as
propositions. Choice here means the mere existence of a uniform selector,
with elimination into propositions. Choice and quotient soundness at
universe zero concern only propositions. At an inhabited solution an
equivalence between an address and P can be proved exactly when P can.
That weak notion of representation does not provide a translation of an
arbitrary proof. [The two-label quotient](NativePositiveDecision.lean)
shows that representing propositional extensionality and the two other
principles at universe one implies excluded middle for arbitrary P.
The argument provides no algorithm for deciding arbitrary statements.

The checker treats earlier assertions as atoms. Lean still defines the
syntax, finite sequences, proof trees, quantifiers, equality, recursion,
and the meaning of a certificate. The object calculus recovers laws about
its inference rules. Its verification still takes place in Lean.

## Quadrance and spread

[Signed readings](NativePositiveMetric.lean) have a joint domain, unique
values, symmetry, normalization and tests for vanishing spread. Both inverse
products are derived. [The finite axis](NativePositiveFiniteAxis.lean)
defines positivity through multiplications of successor drawings.
[The labeling theorem](NativePositiveFiniteLabels.lean) identifies finite
scalar drawings with Gaussian rational labels and fixed drawings with real
ones. [The projection residual](NativePositiveFiniteBounds.lean) proves that
both compact readings are nonnegative and sum to the unit on finite drawn
rows. Quadrance is positive exactly for distinct row labels. Spread is
positive exactly off incidence.

[For arbitrary rows](NativePositiveRows.lean) the metric laws are equivalent
to absence of self-incidence. [Triple definiteness](NativePositiveTriple.lean)
is equivalent to the same condition. [For arbitrary representatives](NativePositiveGram.lean)
one also needs stability of equality, meaning that double negation of equality
implies equality. The earlier global proof of no self-incidence still uses
the three Lean axioms.

## Verification

From this directory on the recorded host, run

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The last command compiles all 37 new mathematical modules with warnings
as errors into a fresh directory using the pinned predecessor artifacts.
It regenerates and compares [the Lean inventory](core-owners.json).
[The source index](theorems.json) covers 314 explicit theorems, including
30 private. Of those, 310 have empty axiom reports. Across all 639 owned
declarations, including generated ones, the only four with dependencies
on `propext`, `Classical.choice` and `Quot.sound` are `Three.row_laws`,
`Three.metric_iff_stable`, `solution_exists` and `solution_isomorphism`.

[Boundary checks](boundary.json) cover every public theorem statement and
the proof dependencies of all 280 public theorems with empty reports.
The twelve named arithmetic exclusions apply to the 26 listed proof roots.
Index arithmetic is used elsewhere. An empty axiom report concerns Lean's
transitive constant dependencies. It leaves the kernel, definitions and
hypotheses of the theorem in place. See [open obligations](foundation-progress.json).
