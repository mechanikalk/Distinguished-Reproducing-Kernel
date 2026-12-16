# Recovery of the checker on the marked axis

[The final theorem](NativeAxisSolution.lean) puts the correctness of the
checker and its comparison with the [previous checker](../work-native-point-checker/README.md)
at the addresses used to verify recovery. This preserves all twenty earlier
readings. The solution condition remains equivalent to the original
membership condition and to the three joint geometric implications
[called Pressure](../work-native-polar-positivity/NativePositivePressure.lean).

## How to read the fold

At a verification address, pack the earlier addresses into a single point
and let each of those earlier statements hold. Given the base geometric
conditions, the initial table and a drawing of the key, `fold` produces

* a proof that the output is absent from the input,
* a valid table extending the initial table by the new rule,
* a target and an accepted script with one instruction, and
* the output statement, including the direct laws of the checker and its
  precise agreement with the numbered interpretation.

The proof establishes validity of the rule before using the script.
Omitting the output from the inputs rules out an immediate appeal to the
conclusion. The earlier truths still carry real mathematical content.
For a packed block, [inputs_iff](NativeAxisSolution.lean) proves their
conjunction equivalent to Pressure under the base conditions. It would
be circular to use this implication alone to establish those truths.

[return_verification](NativeAxisInternal.lean) gives a more general result
over points. Add the direct verification laws to each new output of any
supported assignment. The old and new readings agree pointwise, the
strengthened assignment still satisfies support, and recovery works for
that assignment too. [checker_at and original_at](NativeAxisMeaning.lean)
identify precisely the additional claims and the preserved readings.

## What the geometry supplies

Write `Bare` for pencil moves, reflection, projection and the exclusion of
a box. A `Frame` adds that a unit step from a mark never lands at an origin.
[Pressure implies a frame](NativeAxisPressure.lean). A return would make
an alternating sequence of the origin and unit pass the rapid sequence
tests. Completion and compatibility with addition would identify the
origin and unit. This argument still uses the numbered test language.

[Marks](NativeAxisLanguage.lean) belong to every predicate containing the
origins and closed under unit steps. This gives induction directly.
[Addition and multiplication](NativeAxisArithmetic.lean) on marks satisfy
the unique recursive equations. [Recursion](NativeAxisRecursion.lean)
also defines powers. For the equality signal, solve
\(d=x-y,\ d z=0,\ d t+z=1\). The unit signal agrees with equality and with
agreement of incidence rows on the axis. The proof still uses Lean equality.

A [cell](NativeAxisCell.lean) encodes the pair \((x,y)\) by
\((x+y)^2+x+1\). Both entries are strictly smaller than the code.
The origin encodes the empty word. A table, an input word, a target and
a script now each fit in a single point. [The initial point](NativeAxisInitial.lean)
is built from origin, unit steps and pairing. A separate proof compares
the order and contents of its twenty instructions with the old table.

[The checker](NativeAxisMachine.lean) combines membership, coverage, lookup,
execution and acceptance. [Soundness and completeness](NativeAxisReach.lean)
compare acceptance with consequence for every assignment respecting a
well-formed table, with well-formed input and target words. The converse
uses reachability as one such assignment.

## Two different uniqueness results

Under `Bare`, [the five checker equations together](NativeAxisCycles.lean)
have a unique pointwise solution exactly when unit steps never return to
the origin. A return gives another lookup relation with the same acceptance
relation. This argument establishes necessity for joint uniqueness only.

A small [equivalent test](NativeAxisObservation.lean) asks whether an empty
script on an empty table can obtain the singleton containing the origin
from no input. The singleton has code one. A return would allow the empty
word to be read as an occupied cell and make that test succeed. Under
`Bare`, rejection is equivalent to no return, as are total point recursion
and the other tests in [boundary](NativeAxisFoundation.lean).

For a fixed frame and its initial table, [support](NativeAxisSupport.lean)
requires each true output to have a rule with true inputs and conversely.
New outputs use all preceding marks as inputs. The empty assignment
satisfies this equation. [Every inhabited assignment](NativeAxisRoot.lean)
agrees pointwise with the marks. This establishes uniqueness of the
truth assignment in a given geometry.

A [readable point](NativeAxisReading.lean) must satisfy every numbered
reading assigned to it. If a return occurs then even late verification
addresses can [coincide with that point](NativeAxisAliases.lean), forcing
a contradiction. Under `Bare`, one readable point is equivalent to no
return. Conversely the no-box reading at address fourteen then works.
Writing down a symbol alone does not provide a proof of its readings.

## Kernel audit

The [statement index](theorems.json) covers 297 written theorems, 41
private. The [ownership report](core-owners.json) covers all 519 declarations
from the 37 mathematical sources, including generated declarations.
Every owned declaration has an empty Lean axiom report. Neither Mathlib
nor Drk occurs among the actual imports, including those of the inventory
tool. The source files still import earlier native modules.

[KernelReplay](KernelReplay.lean) extracts the actual transitive dependencies
of the listed public proofs. It starts a new kernel environment for each
row below, with zero declarations, zero modules and trust level zero.
It rejects axiom declarations, quotient primitives, partial and unsafe
constants. It submits type-checked declarations under their full names,
rechecks the bodies and types, and compares the constructors and recursors
with the ones generated by the kernel.

| Family | Public proofs | Requested declarations | Additional recursors | Final count |
| --- | ---: | ---: | ---: | ---: |
| Direct point proofs | 172 | 495 | 14 | 509 |
| All public proofs, including the direct ones | 256 | 1,746 | 45 | 1,791 |

The [replay inventory](kernel-replay.json) records each name. The larger
run reaches all 41 private written theorems. It covers dependencies of the
public proofs, while the ownership audit also covers incidental declarations.
The [direct closure](boundary.json) has 445 project declarations and 50
from Lean's Init. It contains no natural number, integer, Boolean or list
datatype and uses neither the numbered checker nor the earlier point checker.
The seven nonproject inductives are And, Eq, Exists, False, Iff, Or and True.
The kernel checks their declarations under its own rules.

The successful replay uses the kernel directly. A superseded attempt
in builds/KernelReplay/0001 passed through the elaborator's private name
cache, where declarations from different modules collided. The checkpoint
uses 0003 and rejects panic diagnostics. The [audit script](checkpoint.py)
also checks each replay against the independent dependency report.

This evidence leaves Lean's type theory and the geometric hypotheses
visible. The earlier global metric, existence and isomorphism proofs
still depend on three Lean axioms as listed in [the scope report](foundation-progress.json).
The support result establishes neither unconditional existence of a
marked geometry nor its uniqueness among all candidate geometries.

## Recheck this copy

Run the following in this directory with the recorded Lean toolchain.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The last command rebuilds all 37 new mathematical modules in a temporary
directory against the pinned predecessor artifacts. It compares both
inventories with fresh results, including both empty-environment runs.
