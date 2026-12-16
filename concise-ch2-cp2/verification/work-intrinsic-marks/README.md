# Recovering a comparison from local incidence tests

[select_marks](MarkSelection.lean#L37) takes a binary operation F and three
marks e, f, o. From three simultaneous conditions on the same table it
constructs the internal compact comparison on flags. No classification
of possible geometries enters the proof. The key step is that **one
fixed axial row can force all the pointwise witnesses to agree**.

Write K(x,y,a) for F(x,y) = a and P for the incidence relation Links K.
The inputs are [OrbitSource](../work-native-orbit-return/NativeOrbitReturnRebuild.lean#L18),
[HasReturn](../work-native-role-return/NativeRoleDiagonal.lean#L34) and
[Matching](MarkAgreement.lean#L60). The first supplies a probe frame,
separation, thin incidence rows and a solution of the path equation.
The second requires a diagonal entry at e with the specified return to
its row. The third compares runs with incidence rows. For an arbitrary
ternary relation [MarkTest](MarkTest.lean#L86) also requires uniqueness
at the unit diagonal. This is automatic for F.

## What a row must do

A [paired run](../work-intrinsic-fibres/FibreRun.lean#L38) uses a generator,
expressions evaluated along the marks, a speed bound and a realization
of the paired samples. The test asks which axial rows work for that run.

* [Tag](MarkPoint.lean#L37) pairs an axial row with an incident axial
  point. For the isolated origin, Tag pairs it with itself. This convention
  leaves incidence P unchanged.
* [Tracks](MarkLocal.lean#L38) holds for row y and run U if at every mark j
  and every sample u there, some axial point z tagged by y can be reached
  from u in two successive incidence balls with squared radius parameter
  1/(j+1). Each mark can use its own z and intermediate point.
* [Matching](MarkAgreement.lean#L60) asks that each paired run have exactly
  one such row, and that at least one endpoint of each incident axial pair
  occur as such a row for some run.

These two requirements operate on the **same** incidence relation. For
example, if P(x,y) holds on the axis and row x works for a run, the
candidate at every mark must be y. A different candidate would give x
two axial neighbours. At the origin the isolated row is unique.

## Why the witnesses agree

[Existence](MarkPoint.lean#L54) and [uniqueness](MarkPoint.lean#L44) of
the tagged axial point follow from the recovered geometry. Together
they allow the quantifiers over the marks and the tagged point to be
exchanged. [tracks_iff](MarkLocal.lean#L55) proves this even before
assuming that U is an admissible run.

    One fixed row passes every mark, with a candidate at each mark
        ⇔
    One point tagged by that row works at all marks simultaneously.

[One uniquely matched run](MarkAgreement.lean#L44) forces at most one
match for any other run. [one_iff](MarkAgreement.lean#L65) therefore
allows the uniqueness check to be made just once, provided every run
has some match and the matches cover the axial contacts.
[common](MarkTest.lean#L37) proves that a matched run has a unique
meeting point and identifies every row tracking it.

The test still asks for a **common row** across all marks. Establishing
individual witnesses with a different row at each mark would be
insufficient. [matching_iff](MarkTest.lean#L54) proves equivalence with
the earlier global meeting conditions under the geometric tests.
[recover_cells](MarkTest.lean#L104) recovers the earlier formulation
in terms of exact table outputs. This changes the form of the input
and makes the role of the polarity explicit. It does not establish a
strict weakening or derive matching from bare reproduction.

## What is selected

Every row response on a paired run is exactly the value of F in that
row at the recovered point. Write π for the projection from a flag
to its point. The constructed comparison has the two components

    G(u,v) = (F(πu,πv), F(πv,πu)).

Whole comparison holds for both F and G. Full closure, a full basis and
a marked realization hold on the flags. [The relational equivalence](MarkTest.lean#L97)
precedes any column evaluator. The later construction uses the
[three-column proof](../work-intrinsic-fibres/FibreClosure.lean#L37).
[original](MarkSelection.lean#L62) gives the exact condition for closure
and whole comparison on F itself, existentially over the frame with a
nontrivial motion fixing e and f.

[returns_again](MarkEntry.lean#L56) proves the same test at the lifted
marks. It also records the original test, closure, whole comparison,
the infinite equation and the statements at every finite stage in the
recovered table. [exists_marks](MarkEntry.lean#L38) equates existence
of a passing operation with existence of a closed operation with whole
comparison. The proof is conditional. [Even the relational test](MarkTest.lean#L107)
implies WLPO for Boolean streams. Unconditional existence, a unique
fixed point of the primitive datum, and the identification with the
classical analytic CH²/CP² spaces remain open.

## An explicit failure of matching

[mark_gap](MarkGap.lean#L26) uses the [countable example](../work-intrinsic-escape/README.md)
with both signed partners, exact marked return, whole comparison,
centre roots and a nontrivial motion periodic on the axis. Every run
has at most one tracking row. Yet one fast paired run has none, and
there is an incident axial pair for which neither row tracks any run.
The two failures are proved together. Pairwise independence is open.
The construction shows that a new argument for matching must use more
than those return and symmetry properties.

## Verification

The [input audit](probes/Inputs.json) traces 13 roots. MarkTest uses
127 declarations including logical primitives. Compared with the
[earlier test](../work-intrinsic-escape/probes/Inputs.json), the trace
drops Intersects, ReplyAt, Replayed, EdgeReturn and RowTest. The four
new definitions are Tag, Tracks, Matching and MarkTest. The global
meeting predicate appears in the proof and its consequences only.

[The audit](marks-audit.json) covers seven local mathematics modules,
[21 theorems](theorems.json), four definitions and one generated matcher.
Every local declaration is included. Each replay uses an empty Lean
4.29.1 kernel environment at trust level zero.

| Proof | Submitted declarations | Theorems | Additional recursors |
| --- | ---: | ---: | ---: |
| Direct selection | 11,022 | 8,010 | 233 |
| Characterization on relations | 4,350 | 3,098 | 84 |
| Explicit obstruction | 12,076 | 8,751 | 242 |
| Combined | 12,274 | 8,918 | 243 |

The source inherits [37 historical family modules](forbidden.txt).
[The replay](MarkReplay.lean) rejects every declaration owned by those
modules as well as axioms, quotient primitives, unsafe and partial
declarations. None occurs in the proof closures. Neither Mathlib nor
Drk occurs on the import path. The direct and relational proofs use
no field model. The explicit witness and the membership checks use the
constructed field. [Historical controls](probes/Scope.log) outside these
proofs still depend on propext, Classical.choice and Quot.sound.

Each of the 8,918 theorem proofs in the combined replay also receives
two checked membership proofs. One uses the fixed incomplete table.
The other is conditional on a whole realization. Recording follows
proof checking and leaves hypotheses intact. The Lean kernel and its
rules remain trusted.

Inspect the statements and follow dependencies from this directory.

```sh
python3 -B probes/query.py Marks.MarkTest --list
python3 -B probes/query.py Marks.select_marks --to Marks.unique
python3 -B probes/query.py Marks.recorded_gap --to Escape.diagonal_step
```

The proof reader needs only the proofs folder, Python and a matching
Lean installation. Set MARKS_LEAN_ROOT to its directory if necessary.
The reader uses Lean to call the kernel. The exported proof files have
zero imports. The second command verifies the [checkpoint](checkpoint.json)
including both clean builds and the inherited inputs. The third also
regenerates the inventory, replays the exports and runs another build.

```sh
python3 -B proofs/recheck.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```
