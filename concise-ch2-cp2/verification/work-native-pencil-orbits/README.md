# Projective motions, arithmetic and the compact pair

This extension of the separate [area development](../work-native-projective-area/README.md) leaves the earlier checkpoints intact. Start with [the proof guide](pencil-orbits.md) and [the entry point](NativePencilOrbitDual.lean).

## Three ways to use the result

* Given a binary relation with the [local motion tests](NativePencilOrbitLocal.lean), apply `p.spine.ring` to obtain the [division ring laws](NativePencilOrbitRing.lean) on the first radial line. This proof is independent of the area calculation.
* Given a [Drawing](NativePencilOrbitMarks.lean), apply [Drawing.recover](NativePencilOrbitReturn.lean) to construct the compact quadrance and spread. Each measurement graph recovers the arithmetic and generates both signed tables.
* Given a [compact candidate](NativePencilOrbitData.lean), [CompactData.drawing](NativePencilOrbitData.lean) proves the needed normalization, [CompactData.partner](NativePencilOrbitPair.lean) gives the unique reciprocal partner up to pointwise agreement in that frame, and [Paired.replay](NativePencilOrbitReturn.lean) reconstructs both tables.

[ClosedDrawing.solution](NativePencilOrbitDual.lean) connects the construction to the supported solution with `Cover` and `Settled`. The [scope record](foundation-progress.json) lists the hypotheses. It remains open whether the primitive invariance requirement forces them or uniquely selects a full CH²/CP² realization.

## Verification

The [index](theorems.json) covers 173 explicit theorems across 37 mathematical modules, including one private lemma. [Ownership](core-owners.json) covers all 279 declarations, including compiler-generated declarations, with empty axiom lists. No Mathlib or Drk imports occur in the audited environment. [Boundary checks](boundary.json) show that 160 public proofs avoid Lean natural numbers, with 119 also free of Bool, Int and List. The 12 remaining public proofs connect to the inherited numbered solution.

[Seven kernel replays](kernel-replay.json) start with no declarations, zero imports and trust level zero. The largest submits 5,625 dependencies of the 172 public proofs and generates 140 further recursors. The private lemma occurs in this closure. The [arithmetic replay](KernelReplay.lean) checks five proofs with just 408 dependencies, including the full radial division ring argument. Lean's type theory and kernel remain the basis of verification.

Run the following from this directory with the recorded Lean installation and pinned earlier artifacts.

```sh
python3 -B check_theorems.py
python3 -B check_boundary.py
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The last command compiles the extension in a temporary directory, reuses the checked earlier artifacts, and compares the two regenerated inventories. Independent reviews cover the [geometry](reviews/geometry-review.json), [projections](reviews/projection-review.json), [arithmetic](reviews/arithmetic-review.json) and [integration](reviews/integration-review.json).
