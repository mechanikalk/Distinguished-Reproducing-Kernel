# What current admission does not specify

`NativeJointAdmissionBoundary.lean` proves a counterexample using the exact
`NativeJointGenericSentence.Generated` and `Admitted` definitions. The model
uses five residues, arithmetic modulo five, the inverse table
`0↦0, 1↦1, 2↦3, 3↦2, 4↦4`, and identity star. Associativity, commutativity,
zero/unit laws, additive inverses, distributivity and inversion of each nonzero
residue are verified by finite kernel computation. No field laws are assumed.

For each of the two faces, the state's kernel is literally the prescribed
native kernel, its phase is one, and its direction is `(1,0)`. The index carrier
is the nonempty type `Unit`. Its section is zero and is represented by the
empty finite row list. Thus both exact admission and generation propositions
hold, without an empty-index shortcut.

The point `(1,2)` is nonzero and has star-norm `1+4=0`. The diagonal is nonzero
and `1+1≠0` also holds. Therefore current generation/admission plus nonnull
existence, a nonzero diagonal and exclusion of characteristic two do not entail
the two-coordinate anisotropy proposition. This identifies missing defining
data; it does not assert that anisotropy is false in the intended complex
geometry.

The anisotropy formula is spelled locally with exactly the same scalar
expression as `NativeJointConditionalHalvingMeaning.Anisotropic`, avoiding
that module's complex semantic imports. The finite model is not claimed to
realize the original complex CH2/CP2 geometry. No soundness theorem for all
native checker rules, universal checker nonprovability result, or obstruction
to strengthening the datum is asserted.

Strict source build: `builds/NativeJointAdmissionBoundary/0002/result.json`.
Compiled owned declaration/axiom report:
`builds/AdmissionBoundaryAxioms/0002/result.json` and `owned-axioms.json`.
There are 35 owned declarations and 27 theorems. Four declaration axiom sets
are empty and 31 contain only `propext`; the latter already occurs in the
finite scalar data. No `Quot.sound`, choice, Mathlib or Drk dependency occurs.
The collector imports 2,056 modules including Lean's inspection tools.
This small inventory is not a full transitive file/dependency-graph audit.

The first source and collector failures are preserved. Existing sources,
native inference rules, and previously built artifacts were not modified.
