# Which comparison reproduces itself?

For any comparison K with an `OrbitSource`, incidence and the unit determine a new table T = `HeightTable K`. [Reconstruction is idempotent](NativeIncidenceHeightProject.lean#L52). [T verifies all six recovery conditions](NativeIncidenceHeightEntry.lean#L45), its own fixed point equation and the rule relating verification to truth. This step requires neither height test on K.

[The main theorem](NativeIncidenceHeightEntry.lean#L27) proves K agrees with T under the six conditions below. It proves uniqueness among sources with the same incidence and unit that pass both tests. It also recovers the [intrinsic chart](../work-native-intrinsic-bits/README.md), including arithmetic, quadrance, spread and the two truth values. Agreement means equivalence at every triple of points.

[The geometry of the state](Datum.md) explains which form of reproduction fixes a unit, how a pair of scalar coordinates is recovered and what a change of labels preserves. The separate numerical comparison can be checked with `python3 -B compare_model.py`. It uses three Lean axioms through the older coordinate model and is excluded from the native inventory.

## Inputs and conclusions

[The earlier construction](../work-native-orbit-return/README.md) supplies the meanings of source and exact return. [These six conditions together are equivalent to exact return](NativeIncidenceHeightSelection.lean#L55).

| Condition on K | Content |
| --- | --- |
| `ProbeFrame K e f o` | Contrast, coverage of the unit axis, orientation and exchange under the specified probes |
| `DistinctAxis (Links K) e` | No other point shares a radial point's incidence row |
| `¬ Box (Links K)` | Two distinct points cannot have two distinct common neighbors |
| `PathEquation K e f o (K e e)` | The paths reproduce the comparison using its own diagonal for the stopping predicate |
| `WithinHeight K` | Every observed unit diagonal label is reached at some stage |
| `FillsHeight K` | No such label occurs at a stage where a further strict cut is possible |

The first four [give an orbit source](NativeIncidenceHeightThin.lean#L113), deriving `Thin` and `OrbitSeparated`. The last two constrain the observed labels. They need separate evidence on an arbitrary input. See [the proposed wording of the datum](Datum.md).

## Where the cubic comes from

Start with all points. Intersect with an incidence row that removes at least one point. [Keep every possible resulting set](NativeIncidenceHeightRows.lean) so a branch that stops early cannot decide the answer. At each step multiply the current reading by the unit plus the projective pairing. Start at the unit. [The projective and paired constructions agree at every stage](NativeIncidenceHeightReader.lean) on a source.

[The corner and anchor give three successive cuts](NativeIncidenceHeightDepth.lean#L46). A fourth would produce a forbidden rectangle. Hence the last reading applies the factor three times. The terminal rule takes no exponent. [The comparison with the compact cubic](NativeIncidenceHeightSelection.lean) and [the reflected inverse for the opposite table](NativeIncidenceHeightDual.lean) are separate theorems.

The [generated positive powers](NativeIncidenceHeightPower.lean#L130) supply a check under `DualTests`. Exact return in this family holds precisely at the third mark.

| Power | Reached | No early occurrence | Exact return |
| --- | --- | --- | --- |
| First or second | Yes | No | No |
| Third | Yes | Yes | Yes |
| Fourth | No | Yes | No |

For the fourth power the label never occurs, so the prohibition on early occurrence holds vacuously. [The independence proof](NativeIncidenceHeightEntry.lean#L54) constructs first and fourth power witnesses from a source. They preserve incidence and agree on all `Transport`, `Coupled` and `LinkedPair` tests. Each fails exact return. They do not refute uniqueness with all conditions imposed.

## Definitions and assumptions

[The 19 draft definitions and the revised seven](Definitions.md) are listed with their formulas. Four definitions construct the reader, two state tests and one constructs the opposite comparison. Naming a predicate gives no evidence for it. [The verification equivalence](../work-native-intrinsic-bits/NativeIntrinsicBitsLogic.lean#L23) takes a proof of P to a verified reading of P and conversely, given a source. A reading obtained using P retains the premise P.

Existence of a source from the primitive datum, identification of the full complex spaces and recovery of Lean's own rules from the datum remain open. See [the scope and inherited questions](foundation-progress.json).

## Verification

The [theorem index](theorems.json) covers 120 explicit theorems across 20 modules. Their axiom lists are empty. The module inventory includes seven written definitions and nine compiler-generated match helpers. The native audit uses no Mathlib or Drk import. No proof in this group uses `Nat`. Of these, 60 also avoid `Bool`, `Int` and `List`, including the main theorem. Comparisons with the earlier signed dual use `Bool`.

| Empty kernel replay | Roots | Submitted declarations | Extra recursors |
| --- | ---: | ---: | ---: |
| Seven definitions | 7 | 45 | 8 |
| `joint_height_recovery` | 1 | 1,337 | 29 |
| All explicit theorems | 120 | 3,935 | 59 |

[The replays](kernel-replay.json) start with zero imports, zero declarations and trust level zero. They check terms under Lean's type theory. The [dependency audit](check_boundary.py) excludes `Cube`, `Dual`, `Scan`, `JointStop` and `ReturnsAt` from the definitions and the main theorem.

Run these checks here with the pinned predecessor artifacts available. The last command recompiles all 20 new modules in isolation and compares both regenerated audit reports.

~~~sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B checkpoint.py --dry-run
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
~~~
