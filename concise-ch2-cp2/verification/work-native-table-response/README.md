# From one projective reading to the fixed table

This independent Lean extension builds on the [polar transport checkpoint](../work-native-polar-transport/README.md). See the [proof guide](table-response.md), [entry point](NativeTableResponseDual.lean), [theorem inventory](theorems.json) and [scope inventory](foundation-progress.json).

## What is proved

* [MotionData](NativeTableResponseMotionData.lean) requires a marked local projective geometry on the incidence recovered from a table, one occupied cell, and a rule relating every pair of entries with the same dilation probes. The rule has no prescribed step count. The table may have several outputs per cell.
* [Totality](NativeTableResponseClock.lean) and [determinacy](NativeTableResponseDeterminacy.lean) show that every cell has a radial output and single-valuedness at the marked diagonal is equivalent to single-valuedness everywhere. [Rigidity](NativeTableResponseRigidity.lean) shows that the whole set of labels at that cell determines the entire table once incidence and unit are fixed.
* [Recovery](NativeTableResponseRecovery.lean) derives the anchor and commutative multiplication. It obtains both projective measurements. Either complete reading recovers the arithmetic graphs, marked powers, inverses and bit operations.
* [The return map](NativeTableResponseReturnMap.lean) uses finite secants to reconstruct the compact table. It preserves both readings. Its fixed points in this class are precisely the previous compact data. [OneReading](NativeTableResponseOneReading.lean) proves that each available reading has a unique fixed table up to entrywise agreement on the given carrier, with a unique reciprocal partner under the closure rules.
* [The alternative](NativeTableResponseFixed.lean) gives a sharp limit. From any solution one obtains a different candidate with the same incidence, motions, quadrance and spread. Remeasuring it returns the original solution.
* [The report](NativeTableResponseReport.lean) is available at every [supported level](NativeTableResponseSolution.lean). The bridge from a reconstructed pair to closed drawings on flags retains coverage and settling.

The assumptions on projective geometry and synchronized motion remain open at the level of primitive reproduction. This result supplies a reconstruction within those conditions. A full CH²/CP² realization and uniqueness from the primitive datum are still open.

## Verification

The [ownership audit](core-owners.json) reports empty axiom lists for all 305 owned declarations in 60 mathematical modules. All 231 explicit theorems are public. The [dependency audit](boundary.json) finds 220 proofs free of Nat, Int and List, with 115 also free of Bool. The other 11 connect to the numbered solution. There are no Mathlib or Drk imports in the audited development.

The [seven kernel replays](kernel-replay.json) start with zero declarations, zero imports and trust level zero. The full replay submits 6,168 declarations and generates 147 further recursors. This is a dependency and type-checking result in Lean. It retains Lean's inference rules and all stated theorem premises.

Run these checks from this directory with the pinned compiler and earlier artifacts.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The rebuild uses a temporary output directory for the 60 modules and regenerates both inventories. The seven [source reviews](reviews) cover disjoint groups. The snapshot includes the prior checkpoint's evidence.
