# One bit per pair determines contact

The unpaired scalar cubic forgets which two names gave the parameter.
Keep the two names and ask just whether the compact output has a constant row.
The resulting relation recovers the original contact entry by entry.
See the [three-page note](one-bit-per-pair.tex) for the formulas and the full frame test.

## Results

* [minimal_relation](BitSelection.lean#L67) starts with exactly the three clauses
  of [polar_select](../polarization/RHPolarSelection.lean#L46). Each original
  table gives one compact trace, independent of the unit. Reading back that
  trace recovers the original table on the same names.
* [bit_intrinsic](BitSelection.lean#L25) takes only the carrier and a binary
  relation D. Its compact trace test is equivalent to recovery of the datum,
  the inverse, all eligible units, the pairing and its adjoint.
* [bit_boundary_exact](BitSelection.lean#L50) separates the two return laws
  from existence. The decoded table always satisfies both laws. It has a hit
  exactly when D admits a frame. A universal relation decodes to an empty table.
  The additional diagonal test selects which face gave D.
* [bit_minimum](BitMinimum.lean#L18) rules out a single unary predicate on
  the same row classes when recovery must respect relabelling and no names
  are distinguished. A blank row, a self-contacting row and a live row
  without self-contact must be distinguished. Swapping any two violates
  contact. This bound concerns arity alone.

## How the proof works

1. [BitImage](BitImage.lean) defines the observation by existentially
   binding the output and the common entry of its row. The selected faces
   identify this test with the compact zero level. [BitOpposite](BitOpposite.lean)
   proves exchange of the levels using the sum relation supplied by the frame.
   All candidate probe sums are quantified internally.
2. The recognition test binds a single mark e with both a frame at e and
   failure of D(e,e). The frame and sign are proved for every original
   compact trace. Conversely the same frame on a passing table supplies
   the selected faces. Reversing the sign gives self-contact at that mark
   and discharges the input of polar_recover. Turning twice returns D.
3. [BitViews](BitViews.lean) eliminates sums from contact recovery.
   The two levels have identical directional views. In every table R with
   those views compare R(y,x) with R(e,e). [BitReturn](BitReturn.lean)
   proves this decoder agrees with the inverse and treats inputs without
   a frame. The decoder receives neither contact nor a chosen mark.
4. [BitReading](BitReading.lean) replaces the reference entry by R(e,a)
   to recover the paired value at any eligible e. [BitAdjoint](BitAdjoint.lean)
   recovers the adjoint by reversing the inputs. Contact and trace equality
   are pointwise logical equivalence. Values are determined up to equal rows,
   without choosing representatives.

This settles recovery for the paired trace. Recovering the pair labels from
the bare scalar graph is excluded by the earlier [coordinate comparison](../cubic-change/).
A separate question is whether a shorter recognition test is equivalent.
It would take both implications, or a separating relation to refute a proposed test.

## Verification

The only upstream Lean import is RHPolarSelection. The general proof uses
the existing logical rules, no new host declarations or axioms and no
host arithmetic. [minimal_relation_model](BitSelection.lean#L99) supplies
a nonempty example via polar_closed. The existing model uses Lean naturals
and is excluded from the general proof.

The following checks passed from the parent directory.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B minimal-relation/check_minimal.py
python3 -B minimal-relation/test_minimal.py
python3 -B minimal-relation/check_minimal.py --replay --selection-cache .build/thermal-stage
```

The [saved inventory](../verification/minimal-relation/) records source hashes
and kernel data. Replay uses the prepared compiler and base proof archive,
the existing selection patch and a source-checked selection cache. Omit the
cache option to rebuild selection. All eight local modules were compiled.
The empty kernel accepted 6,576 declarations including the model, with
3,316 in the general proof. It rejected a corrupted proof. The checks cover
5,191 theorem statements, the unchanged input and target, the relational
definitions and negative controls for extra premises, imported arithmetic,
a supplied contact and missing proof steps.
