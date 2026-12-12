# Constructed scalar and datum foundations

The entrypoint `NativeDatumFoundations.lean` imports no Mathlib or Drk modules.
All changes are in the separate `concise-ch2-cp2` copy. The earlier source and
proof artifacts are preserved; the previous README is archived in `provenance/`.

The construction now proves, without supplying these laws as assumptions:

- The canonical integer action quotient has exact Gaussian integer normal forms,
  a nonzero unit, no zero divisors, and positive two-coordinate anisotropy.
- That quotient embeds faithfully into a constructed Gaussian rational field.
  Every field element is an explicit finite expression in the embedded integer
  quotient and the constructed reciprocal. Both inverse laws and uniqueness of
  inverse follow from the norm formula, including a real inverse of two.
- The two-coordinate point group, anti-linear companion quarter-turn, and axis
  reflection satisfy the actual group and symmetry laws. The positive Hermitian
  form is anisotropic. The companion has no nonzero fixed point and returns after
  four applications. It differs from multiplication by the scalar imaginary unit.
- The determinant identity yields Cauchy-Schwarz and a nonzero hyperbolic kernel
  denominator on the norm-below-one ball. The actual kernel then cancels its
  cubic denominator. The compact diagonal base and kernel are nonzero.
- The unchanged complete conditional native certificate is interpreted with the
  actual field inverse. Both signs have explicit generated, admitted states with
  nonzero directions and uniquely determined outputs.
- The original guarded scalar rule is sound for this field, with true guards
  extracted from its context. The unchanged conditional halving certificate and
  its numeric code yield halving after the concrete anisotropy and diagonal
  antecedents are proved.

`full-datum-bridge/NativeGaussianComplexBridge.lean` is a separate comparison
with the original Drk realization. It proves an injective scalar and point
embedding, preserves arithmetic, genuine inverse, conjugation and norm, and
matches the original signed cubic kernels and companion operation. This
comparison retains Mathlib and is not imported by the new entrypoint.

The remaining distinction is mathematical. These results construct and verify a
rational subgeometry; they do not prove that the full primitive datum forces
this construction, uniquely determines an entire complex completion, or recovers
the analytic/RKHS geometry. The integer quotient here uses its explicitly
constructed point action; its identification does not classify arbitrary point
actions. The original admission predicate already presupposes complex scalars
and has no hidden extra anisotropy clause from which those scalars were derived.

The new halving conclusion is a semantic application of the existing conditional
certificate. It is not a new unconditional native proof code or a new
execution-datum solution-member theorem. Positive compact/tangent anisotropy
must not be confused with anisotropy of the indefinite homogeneous CH form.
Unique output for an admitted input does not establish primitive whole-datum
uniqueness. Lean's type theory and the measured standard axioms remain.

`checkpoint.json` binds the strict source builds, complete compiled ownership
and builtin-axiom inventories, source reviews, preservation report and limits.
The field and guarded-scalar packages additionally have independent dependency
graph and axiom-closure audits. No fresh whole-project rebuild is claimed.

From the separate copy, verify the recorded artifacts and recheck the entrypoint:

```sh
python3 verification/work-datum-foundations/check_entrypoint.py
```

This command reuses the checked import artifacts; it does not rebuild them.
