# Which comparisons must return?

The main proof [select_rows](EscapeReturn.lean#L60) constructs the internal
compact comparison directly from one comparison function and three common
marks. It uses no list of possible geometries. Its hypotheses still matter.
[The explicit example](EscapeBoundary.lean#L28) shows precisely how the
construction can fail even with both signed partners and exact return at
the marks.

## The test on the original table

Write K(x,y,a) for F(x,y) = a, P for the incidence relation Links K and
e, f, o for the marks. The theorem requires all three tests at once.

1. [OrbitSource](../work-native-orbit-return/NativeOrbitReturnRebuild.lean#L18)
   supplies a probe frame, orbit separation, thin incidence rows and a
   solution of the path equation.
2. [HasReturn](../work-native-role-return/NativeRoleDiagonal.lean#L34)
   requires a diagonal output at e whose back-projection returns to the
   specified row. For a general ternary relation,
   [RowTest](EscapeReturn.lean#L36) also requires uniqueness there.
   A function gives uniqueness immediately.
3. [EdgeReturn](EscapeCell.lean#L46) requires the original cell of every
   incident pair on the axis to be reproduced in at least one direction
   by a row that answers every admissible run exactly once.

A [paired run](../work-intrinsic-fibres/FibreRun.lean#L38) has a generator,
expressions evaluated at the marks, a speed bound and actual paired
samples. A [meeting point](../work-native-projective-continuity/NativeContinuityIntersection.lean#L29)
is connected to each sample at mark j by two successive incidence balls
with squared radius parameter 1/(j+1). The relations used in this test are
defined from incidence. The proof assumes no scalar field, external
quadrance formula or chosen limit operation.

[ReplyAt](EscapeCell.lean#L37) says that row y can answer run U with a
when some point z meeting U has K(y,z,a). This definition allows no
reply, one reply or several. In particular, **a reply already entails a
meeting point**. This is where the existence requirement enters.

Under marked return, [responses_iff](EscapeContact.lean#L66) gives an
equivalent way to supply the third test.

* One axial contact has a unique reply on the witnessing run and row.
* Each paired run receives at least one answer somewhere. The row can
  depend on the run.
* For each axial incident pair x, y, some run reproduces the original
  output of (x,y) in row x or the original output of (y,x) in row y.

The first clause [gives a generator and separation at the unit](EscapeContact.lean#L41).
Consequently every run has [at most one meeting point](EscapeSingle.lean#L38)
and each row has at most one answer on it. The second clause gives
existence. In the third, [the original label identifies the endpoint](EscapeCell.lean#L78)
because an axial contact row has just one axial neighbour.
[edge_iff](EscapeReplayRows.lean#L63) recovers the entire earlier
[Meets](../work-intrinsic-fibres/FibreRun.lean#L41) condition in this way
and proves the converse. This is an exact reformulation under the common
hypotheses. No strict weakening is claimed.

## Consequences and limits

[Every reply in every row](EscapeReturn.lean#L54) agrees with the original
table evaluated at the same meeting point. Let π project a flag to its
point. The selected operation reads F in both orders.

    G(u,v) = (F(πu,πv), F(πv,πu))

The recovered flag table satisfies full closure, whole comparison and
marked kernel realization. Whole comparison holds on F as well. The
[relational equivalence](EscapeReturn.lean#L47) is proved before asking
for column evaluators. The function theorem uses the earlier
[three-column proof](../work-intrinsic-fibres/FibreClosure.lean#L37).

[returns_again](EscapeEntry.lean#L54) proves that G passes the same test
at the lifted marks. The original table records that fact. The new table
records the original test, its own full comparison and closure, the
infinite equation and the assertions at every finite stage.

[exists_rows](EscapeEntry.lean#L36) equates the existence of a passing
function with the existence of a closed function table with whole
comparison. The proof constructs neither unconditionally. Even for a
ternary relation [the test implies WLPO](EscapeReturn.lean#L81), the
disjunction for each Boolean sequence that all its terms are false or
that this is impossible. Derivation of the tests from a primitive datum,
a unique fixed point up to the intended notion of identity, and a bridge
to the classical analytic CH²/CP² spaces remain open.

## One explicit table, two failures

The [earlier example](../work-intrinsic-probes/ProbeWitness.lean#L19)
uses the countable Pythagorean tower over the rationals extended by i.
The plane over this field has compact operation ((1+h(x,y))³,0).
[exact_boundary](EscapeBoundary.lean#L28) verifies both signed partners,
whole comparison, centre roots, return at the chosen marks, a nontrivial
motion periodic on the axis and separation at the stationary unit.

[responses_split](EscapeSplit.lean#L26) shows that one contact has an
unambiguous reply and that **every** row is single-valued whenever it
answers. The other two requirements fail in the same model.

* One [fast paired run of rational samples](EscapeListing.lean#L40)
  has no meeting point. It gets no answer in any row.
* For [one incident pair](EscapeMiss.lean#L29) no paired run meets either
  endpoint. No run reproduces that contact in either direction.
  The [fourth-root obstruction](../work-intrinsic-completion/GapExample.lean#L34)
  uses a coordinate t with t² = 2. Reaching either endpoint would force
  a fourth root of 2 in the ground field.

This shows simultaneous failure. It leaves pairwise independence open.
The unanswered run [passes every negative column test](EscapeVeto.lean#L39)
vacuously since it has no observation at all. The old recurrence condition
fails, so the earlier joint criterion still detects the example.

### How the rational run avoids a list

Given any list v of ground coordinates, start at p₀ = 0, b₀ = 2 and set

    bₙ₊₁ = 4 bₙ
    pₙ₊₁ = 4 pₙ + dₙ
    uₙ   = pₙ / bₙ

Choose dₙ = 0 if bₙ₊₁ vₙ − 4 pₙ − 2 belongs to the
[decidable cone](EscapeConeBase.lean) of the tower and 3 otherwise.
These choices retain the leftmost or rightmost quarter of the current
interval. [The speed proof](EscapeSpeed.lean) supplies the required
positive rational slack. [rational_run](EscapeRun.lean#L94) proves that
the samples actually occur in a paired run.

For a meeting point with first coordinate r + i s,
[the two incidence balls](EscapeBall.lean#L41) give a ground element a
at every mark m satisfying

    (r − uₘ)² + s² + a² = 4/(m+1).

At m = 4 bₙ₊₁² + n + 1 this forces both 1 ± bₙ₊₁(r − uₘ) to be
nonzero squares. If r = vₙ either digit [gives a contradiction](EscapeApart.lean).
[Listing the entire ground field](EscapeListing.lean#L48) excludes every
possible meeting point. The separate [stationary unit proof](EscapeStationary.lean)
uses an [Archimedean bound](EscapeCone.lean) proved by descending the
finite quadratic stages. The proofs use natural-number recursion directly.
Some definitions are marked `noncomputable` to avoid generating unsafe
executable recursion helpers. The result is a kernel proof of existence,
with no claim of an executable enumerator.

## Verification

There are 123 written theorems, four generated proofs, 25 written
definitions and three generated matchers in 30 local mathematics modules.
All 155 declarations are included. Five definitions concern the general
criterion, namely [ReplyAt, Replayed and EdgeReturn](EscapeCell.lean#L37),
[RowTest](EscapeReturn.lean#L36) and [SingleContact](EscapeContact.lean#L37).
The other 20 support the example. The [12 input traces](probes/Inputs.json)
show 128 declarations for RowTest compared with 127 for FrameTest.
This includes logical primitives and says nothing about the number of
independent hypotheses. The definitions of Meets, FrameTest, the
stationary unit run Basis.Still and the conclusion are absent from
the RowTest trace.

Both fresh builds agree on the [audit](escape-audit.json) and the two
compressed proof exports. For each replay below, [the auditor](EscapeReplay.lean)
starts with an empty Lean 4.29.1 kernel environment at trust level zero.

| Proof | Submitted declarations | Theorems | Additional recursors |
| --- | ---: | ---: | ---: |
| Selection from F | 11,025 | 8,013 | 233 |
| Relational characterization | 4,352 | 3,099 | 84 |
| Explicit obstructions | 12,081 | 8,755 | 242 |
| Combined | 12,265 | 8,911 | 243 |

The combined replay checks two more proofs for each of the 8,911 theorem
dependencies, including local roots. They record the theorem in the
fixed incomplete table and, conditionally, in every whole realization.
The original proof is checked first. A record of an implication preserves
all its hypotheses. The kernel and its rules remain trusted.

The source path still contains [37 earlier family modules](forbidden.txt).
The audit rejects any declaration from them, including private helpers.
The proofs use none. No Mathlib or Drk module occurs in the source import
list. The two general proofs are independent of the concrete field models.
All four replays reject axioms, quotient primitives, unsafe and partial
declarations. [Four historical control theorems](probes/Scope.log)
outside the proof closures still depend on propext, Classical.choice
and Quot.sound. This audit covers the [local theorem inventory](theorems.json)
and its complete dependency graph.

From this directory, inspect a statement or a dependency path.

```sh
python3 -B probes/query.py Escape.responses_iff
python3 -B probes/query.py Escape.select_rows --to Escape.same_entry
python3 -B probes/query.py Escape.recorded_obstructions --to Escape.diagonal_step
```

The first command below needs only the proofs folder, Python and the
matching Lean toolchain. Set ESCAPE_LEAN_ROOT to its directory if needed.
The reader imports Lean to drive the kernel. The exported proofs themselves
carry no imports. The second command verifies the [checkpoint](checkpoint.json),
both build receipts and the chain of inherited inputs. The third also
reconstructs the inventory, replays the exports and runs a new build.

```sh
python3 -B proofs/recheck.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```
