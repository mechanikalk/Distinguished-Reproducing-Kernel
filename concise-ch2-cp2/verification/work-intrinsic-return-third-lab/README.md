# Can the other return conditions force visibility?

[The counterexample](ThirdLabCounter.lean#L127) gives a negative answer for the
[current return datum](../work-intrinsic-return-recurring-reading/ReturnReadingCriterion.lean#L39).
It is an existential theorem with no hypotheses. The twelve labels satisfy
the full product test, symmetry of incidence, the shift, local turns, a
quiet second mark with a bridge to the first, preservation and recurrence.
Yet for **every** pair of marks there exists a row silent on both directions
with a positive entry elsewhere. Changing marks cannot repair the failure.
The [missing clause](../work-intrinsic-return-recurring-reading/ReturnReadingFrame.lean#L40)
is exactly

```lean
∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x
```

## Construction

A label consists of an index A, B or C and an even-parity vector of three
bits. The suffixes 0, 1, 2, 3 encode 000, 110, 101, 011 in that order.
The [contact table](ThirdLabTable.lean#L23) records whether the vector at
the first label has a different bit at the second index than the second
vector has at the first index. Use e = A0, o = A1, f = C0.

* Cycling indices and vector coordinates and toggling the first two
  bits on indices A and B give [transitive symmetries](ThirdLabSymmetry.lean#L80).
  In particular, cycling carries C0 to A0.
* [Every pair has a common contact](ThirdLabSymmetry.lean#L95). Each
  radial direction therefore contains only its own label. Rows are
  [distinct](ThirdLabSymmetry.lean#L126), so line motions must fix all
  labels. This makes the [products](ThirdLabCounter.lean#L109) and
  [preservation](ThirdLabCounter.lean#L100) tests particularly simple.
* Toggling the first two bits at **all** labels is a
  [parallel shift](ThirdLabCounter.lean#L47). It complements every A and
  B column, preserving equality of readings within each column.
  The shift has no fixed point, so the stationary-point implication
  holds vacuously. [Each label also loses and regains a positive comparison](ThirdLabCounter.lean#L85)
  in two steps.
* [Every pair has a common silent row](ThirdLabSymmetry.lean#L117)
  and every row has some contact. For example, B0 misses both A0 and C0
  and meets A1.

These are finite, periodic orbits. There is no empty row, and o is only
the candidate in the shift clause. This example does not satisfy indefinite
strict growth of a history, or establish a higher-dimensional Hermitian
model. It proves independence of visibility from the other clauses of
this specific relational criterion. It leaves the implications of any
stronger reproduction principle open.

## Check

Run `sh check.sh` here with the existing upstream object files on the
paths in `lean_path.txt`. The script compiles the three modules in order
using the local Lean 4.29.1 wrapper and compares the reports with the
source declaration names. The reports for
[the table](ThirdLabTable.out), [the symmetries](ThirdLabSymmetry.out) and
[the theorem](ThirdLabCounter.out) cover 45 theorems, nine definitions
and one inductive type. All 55 have empty axiom lists.

## Empty-environment replay

Run `python3 -B replay_counter.py` to regenerate and compare the
[combined input](counter-input.txt), [kernel log](counter-replay.log)
and [dependency names](counter-names.json). The script takes the replay
checker from the recurring-reading audit, compiles the three local
sources together and collects the proof dependencies of all 55 local
declarations. Its elaboration step uses the existing upstream objects.
For verification it starts a fresh kernel with no constants, no
imported modules and trust level zero. It checks all 153 declarations
in that dependency set, including 64 proofs. The kernel generates five
additional recursors and rejects a deliberately corrupted copy of
`counterexample`. This replay covers the counterexample and its
dependencies. The upstream recovery tower has its own audit.

Use `python3 -B replay_counter.py --save` only to refresh the three
receipts after reviewing a source change.
