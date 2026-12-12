# Gaussian rational comparison with the original realization

`NativeGaussianComplexBridge.lean` is an explicitly separate legacy comparison
module. It imports the independently constructed `NativeGaussianRational`
core and the original `Drk` complex-coordinate geometry.

The proved embedding sends `(a,b)` to the complex number with real part `a`
and imaginary part `b`. It is injective and preserves zero, one, the imaginary
unit, addition, negation, subtraction, multiplication, conjugation, inverse,
division and the positive squared norm. Inverse preservation uses the proved
inverse law of the constructed field, including the zero case.

On pairs of these scalars, the literal native signed cubic kernel agrees
exactly with `Drk.FPL.KernelJetCarrier.kernel face 3`, on both compact and
hyperbolic faces. The constructed companion agrees with the actual
`Drk.FPL.CarriedAnchorFrame.companion` for every Gaussian rational phase,
including phase one. These algebraic comparisons impose no unit-direction
or ball-domain premise; geometric admission still imposes its own conditions.

This identifies a concrete subgeometry inside the original realization. It
does not prove that all complex scalars are generated, construct analytic
completion, derive arbitrary datum realizations from the bare closure
equation, or establish uniqueness among all such realizations. Mathlib and
the standard Lean axioms remain in this comparison module. The separately
constructed scalar core and its Mathlib-free entrypoint do not import it.

Successful strict builds and failed attempts are retained under `builds`.
`owned-axioms.json` inventories every declaration owned by the new comparison
module using Lean's axiom collector. `summary.json` records exact source,
artifact and build evidence; this focused inventory is not a new full
dependency-graph audit of the imported legacy library.
