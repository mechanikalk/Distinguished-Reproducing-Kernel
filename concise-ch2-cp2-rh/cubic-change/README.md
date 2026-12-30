# Does the cubic determine contact up to a change of coordinates?

The [previous shear](../cubic-recovery/README.md) changes a contact entry
and leaves every cubic triple unchanged. Its two tables are related by a
change of coordinates. The question here concerns **every** pair of
presentations, even if their marks have different names.

## Internal result

[ChangeCriterion.lean](ChangeCriterion.lean#L77) starts with exactly the
input of [polar_select](../polarization/RHPolarSelection.lean#L46).
A presentation of a graph is a contact table satisfying those same laws
and a self-contact at which it produces that graph. Admissibility never
requires a comparison between the two presentations.

For two presentations of the same graph the following are equivalent.

1. Some correspondence covering both sets of names preserves and reflects
   every entry of the two contact tables.
2. Such a correspondence can match the two marks and preserve and reflect
   all three slots of the graph.
3. A single correspondence of scalar rows respects equality of rows, the
   blank, the mark, addition, multiplication and the scalar adjoint.

The [criterion for the whole graph](ChangeCriterion.lean#L43) quantifies
over all its presentations. It has only a type and the graph as inputs.
It proves an equivalence. It does not supply a scalar correspondence for
arbitrary presentations. There is no presupposed arithmetic on the names.
Equality of rows permits duplicate names.

### Proof and checks on the scope

- [ChangeScalar](ChangeScalar.lean#L18) restricts a marked correspondence
  to the scalar axes. The adjoint is transported through the paired
  motions. All representatives of the blank row work.
- [ChangePlane](ChangePlane.lean#L36) proves the converse by relating both
  coordinates through the same scalar correspondence. The two derived
  frames compute contact by testing the unit level of the pairing.
- [ChangeTransport](ChangeTransport.lean#L19) reads multiplication by every
  multiplier appearing at the mark directly from the graph. It also
  adjusts an arbitrary correspondence to match the marks using the unit
  orbit, and carries the full graph, with unrestricted second input.
- [ChangeBound](ChangeBound.lean#L18) tests whether every diagonal value
  plus some second diagonal value is a count. Counts use the existing
  induction predicate for repeated addition of the mark. Transport of
  diagonal readings, sums and successor steps proves invariance.
- [The obstruction](ChangeCriterion.lean#L53) rules out even an unmarked
  correspondence whenever the two presentations differ on this test.
  [The general result](ChangeCriterion.lean#L65) separately realizes the
  earlier shear as an example where the criterion succeeds.
- [The closed instance](ChangeCriterion.lean#L99) uses the existing
  constructed model through `polar_closed`. It witnesses the positive
  comparison and the general implications. It does not instantiate the
  disagreement in boundedness.

## Verification

Run from the concise RH root with the previous cubic package present.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B cubic-recovery/check_cubic.py
python3 -B cubic-recovery/test_cubic.py
python3 -B cubic-change/check_change.py
python3 -B cubic-change/test_change.py
python3 -B cubic-change/check_change.py --replay --selection-cache .build/thermal-stage
```

The last command recompiles the upstream cubic modules and this package.
It reuses the selection modules after matching the patched sources.
Omit the cache option to recompile those modules as well. The replay uses
the pinned base proof archive, the existing direct-cycle patch in a
temporary directory, the prepared compiler and the shared single-worker
guard with a 9,536 MiB limit. It needs access to the process list. The
other commands check saved inventories and run rejection tests.

The empty-kernel replay checked 3,319 declarations in the general argument.
These are the 3,266 original selection declarations, 29 from cubic
recovery and 24 from this package. The only direct upstream mathematical
import is `FplCubicRecovery`. No new host declarations, library mathematics,
axioms or native arithmetic enter the general argument. The existing Lean
logic and checking kernel are still used. The separate model inherits the
existing natural-number implementation. The combined replay checked
6,579 declarations and 5,193 theorem statements, and rejected a corrupted
proof. The negative controls test changed premises, missing steps, host
arithmetic and detachment of the closed instance.
See the [saved inventory](../verification/cubic-change/).

## External counterexample and remaining formalization

The last two pages of [the mathematical note](cubic-coordinates.tex)
give an ordinary mathematical counterexample. Two orders on the same
rational function field give real closures whose complexifications can
be identified over that field. Their conjugations produce different
contact tables with identical addition, scalar action and cubic graph.
Only one table satisfies the boundedness test. The note verifies the
two returns and computes the graph from the definitions.

This disproves universal uniqueness in ordinary mathematics. To obtain
the full negation inside the restricted Lean project, one still needs
a construction of two valid presentations of a common graph witnessing
this disagreement, or another internal counterexample. No such
construction is used as an input to the general theorem.
