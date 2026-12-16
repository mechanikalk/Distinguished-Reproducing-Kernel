# Transverse motion and the cyclic condition

[Obstruction](ReturnTransverseLabObstruction.lean#L55) · [Geometric model](ReturnTransverseLabGeometry.lean) · [Scalar interface](ReturnTransverseLabField.lean) · [Kernel replay](transverse-replay.log)

This separate lab imports the contact-projection development. It proves the geometric part of a counterexample, conditional on a noncommutative instance of `Concise.TransverseLab.Skew`. That interface specifies a division ring with an involution, normality, square roots, a central normalization factor for each contact rotation, and a propositional equality decision. A concrete scalar instance is outside this lab.

## What the model verifies

Use ordered pairs over the scalar carrier with incidence

    x₁ y₁* + x₂ y₂* = −1.

The origin is (0,0), the reference is (1,0), and the displacement adds 1 to the first coordinate. This displacement has no fixed points, so the condition on stationary points holds vacuously. The transverse motion swaps the two coordinates. The paired actions are left multiplication by a nonzero scalar a and by the adjoint of its inverse.

1. [Left elimination](ReturnTransverseLabPlane.lean#L80) identifies the directions and their readings while preserving factor order.
2. [Contact rotations](ReturnTransverseLabTurn.lean#L55) align all the requested readings. Their matrices act on the right.
3. [Radial trials](ReturnTransverseLabGeometry.lean#L89) use a square root of the target scalar. The coordinate swap commutes with all left scalar actions, including the trial motion.
4. [The full datum](ReturnTransverseLabObstruction.lean#L25) forces every pair of paired motions to commute on rows. Applying two left scalar actions at (1,0) forces their scalars to commute. Any noncommuting witness therefore excludes every choice of marks and motions for the full datum on this same incidence.

The geometric conclusion is conditional even though the Lean axiom lists are empty. The skew-field laws and a noncommuting pair are explicit hypotheses of the obstruction theorem. A separate concrete scalar construction is needed to discharge them. This test concerns the formal contact input and does not establish a classification of all geometries.

## Verification

The six modules build in order Field, Algebra, Plane, Turn, Geometry, Obstruction. The [replay script](replay_transverse.py) reuses the preceding copy's empty-kernel harness and forbidden-module list. It checks 93 named local declarations including 80 theorem proofs. Their closure contains 1,602 declarations including 1,249 proofs. The kernel regenerated 31 extra recursors and rejected a corrupted proof. No axioms, quotient primitives, Mathlib, Nat or Bool occurred in the checked closure.

From this directory, rebuild and compare with the recorded replay using

```sh
ulimit -s 65520
python3 -B replay_transverse.py --rebuild
```
