# Recovering the whole table from a visible paired motion

[Selection](SurvivalSelection.lean#L84) · [Equivalence](SurvivalSelection.lean#L46) · [Singleton example](SurvivalEntry.lean#L27) · [Proof guide](Declarations.md) · [Exact input](proofs/Datum.lean#L444)

Fix an entry function F and write K for its table of triples. Start with **local return and copying**. For each readout U, write S for the [persistent recomputation](proofs/Datum.lean#L411) of K along U. Its two inputs have images that survive at every cutoff with a common offset. The witnessing motions may vary with the cutoff.

## A test on the output itself

[Coupled S](SurvivalMotion.lean#L45) is the only new mathematical definition in these five modules. It uses S alone. A paired motion of the rows and columns preserves S, and applying its row motion alone destroys at least one comparison. In function notation the pattern is

    S(x,y,z)        holds
    S(Mx,Ny,z)      holds
    S(Mx,y,z)       fails

Lean uses relations M and N. Its [LinkedPair](../work-native-total-comparison/NativeTotalPairs.lean#L33) requires totality and surjectivity of each leg, preservation of the specified alignment relations, and preservation of both input orders at every entry. The failure must be exhibited for a particular comparison.

For each generated readout the following three statements are equivalent.

* S has such a motion.
* S contains a comparison between two distinct inputs.
* S agrees with K at every triple.

[One direction](SurvivalMotion.lean#L77) uses the two hits in the pattern. Their first inputs differ, so one is away from the origin. A persistent input away from the origin yields a meeting for U. The same conclusion follows from [a single off-diagonal comparison](SurvivalCell.lean#L45). A meeting supplies a common pair of motions for all entries. Copying excludes any additional labels. [Conversely](SurvivalMotion.lean#L64), the original table has a motion taking the unit to an incident axial partner. If only the first input moves, the incidence becomes a forbidden self-incidence. Agreement transports this witness to S.

[Survival.criterion](SurvivalSelection.lean#L46) proves that asking for such a motion on every response is equivalent, under the two starting conditions, to the [common centre rule](../work-intrinsic-finite-centres/FiniteRule.lean). Even if each response has its own witness, [one motion and one comparison](SurvivalSelection.lean#L66) work simultaneously on every response. The proof first recovers exact agreement and then reuses the original witness. No sequence of choices is made.

## Consequences and limit

[Survival.select_survival](SurvivalSelection.lean#L84) recovers exact recomputation, a unique fixed centre for each compatible unit printer, the intrinsic chart, point logic, the two opposite phase values, and a closed realized whole table on flags. Its proof uses no field model or list of geometric families. [Survival.existence](SurvivalSelection.lean#L111) is an equivalence of existence statements.

The remaining condition is substantive. The [ordered tower example](../work-intrinsic-ordered-tower/README.md) satisfies local return, copying, dual partnership, both orders of symmetry and positive cubic reproduction. [Euclid.singleton](SurvivalEntry.lean#L27) exhibits a readout with **exactly one surviving triple**, (origin, origin, unit). At every finite cutoff, all comparisons and the visible paired motion survive. [A mark excluding the origin](SurvivalOrigin.lean#L27) lets us use the same offset through all cutoffs to keep this triple. Every other triple is excluded by the failed meeting and the copying rule.

Simply requiring a nonempty table, or finding a visible paired motion at every finite cutoff, cannot force its survival through all cutoffs. The theorem leaves open why the datum should quantify over every generated readout. It does not prove an unconditional full realization, establish an analytic identification with CH²/CP², or eliminate the rules of Lean itself.

## Verification

```sh
python3 -B check_entrypoint.py
python3 -B proofs/recheck.py
python3 -B probes/query.py Survival.select_survival --to Survival.forces_meeting
python3 -B check_entrypoint.py --rebuild
```

The first command verifies the sealed builds, inventories and inherited inputs. The second uses only the proof directory and the pinned Lean 4.29.1 toolchain. The third traces the proof graph. The last repeats the full clean build and audit.

* The [standalone statement](proofs/Datum.lean#L444) uses only Lean's implicit Init import. The [checker](proofs/Check.lean#L68) compares the kernel expression of the full equivalence and the 110 project declarations among its 124 dependencies. No declaration from this statement file supplies a proof.
* The [direct export](proofs/Direct.log) replays 12,090 declarations including 8,684 proofs, with no field-model dependency. The [combined export](proofs/Survival.log) also includes the concrete counterexample. It replays 9,504 proofs plus two sets of 9,504 membership proofs, for 32,323 declarations in all. Each membership uses a proof already checked by the kernel. The two scopes are the earlier constructed table and every full realization, conditional on its existence.
* The [inventory](theorems.json) covers all 17 theorems in this stage. The [audit](survival-audit.json) checks every dependency against its actual source module. Earlier family modules occur transitively during elaboration. No declaration from the [excluded modules](forbidden.txt) enters any audited proof. Neither Mathlib nor Drk occurs on the source path. Four older [comparison theorems](probes/Scope.log) still use the three standard axioms. The exports have no imports and use none of those axioms.

Both exports are rechecked from empty kernel environments at trust level zero. The claim is relative to Lean's logic and kernel.
