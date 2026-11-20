import Drk.Papers.NoFreeParameters.ProducedPrimitivePresentationTransport
import Drk.Papers.NoFreeParameters.PrimitiveGeneratorContraction

/-!
Construct a real-linear map from the actual produced primitive vector to a
specified candidate bracket contraction. The actual vector r has squared
metric length 16, so its metric coordinate is scalarReadout/16. This divides
only a coordinate functional: neither kernel nor produced section is rescaled.

The candidate's nonzero bracket operator supplies a nonzero image. Transport
is a separate, explicit calculation: if U r = a r, intertwining on r is
equivalent to B C = a C for the candidate contraction C. Thus constructing
this map and calculating its nonzero image do not establish H/O equivariance.
The source is the actual complex construction; the target bracket is real
and field-neutral. No identification of their boundary data is assumed.
-/

noncomputable section
namespace Drk.FPL.PrimitiveBracketIdentification

open GlobalReturnSuccessor IntrinsicPhaseSuccessor KernelJetCarrier
open ActualPrimitiveContraction ActualPhaseResponseLine ActualGeneratorSector
open ProducedPrimitivePresentationTransport PrimitiveGeneratorContraction
open Filter Topology GeneratedSectionPresentations ActualBoundaryMarker

variable {compact : Bool} {Index : Type*}

/-- The computed real coordinate on the actual primitive line. -/
-- Review role: SUPPORT | PrimitiveBracketIdentification.primitiveCoefficient
def primitiveCoefficient (s : State compact Index) : Vec →ₗ[ℝ] ℝ where
  toFun v := scalarReadout s v / 16
  map_add' v w := by
    simp [scalarReadout, realPairing, overlap, Fin.sum_univ_two, Complex.mul_re]
    ring
  map_smul' a v := by
    simp [scalarReadout, realPairing, overlap, Fin.sum_univ_two,
      Complex.real_smul, Complex.mul_re]
    ring

/-- The phase response is one quarter of the unhalved primitive vector. -/
-- Review role: BRIDGE | PrimitiveBracketIdentification.coefficient_response
theorem coefficient_response {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    primitiveCoefficient s (responseVector s) = 1 / 4 := by
  change scalarReadout s (responseVector s) / 16 = 1 / 4
  rw [scalarReadout_response hs]
  norm_num

/-- The coordinate is normalized by the actual calculated response. -/
-- Review role: MAIN | PrimitiveBracketIdentification.coefficient_primitive
theorem coefficient_primitive {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    primitiveCoefficient s (primitiveVector s) = 1 := by
  rw [primitiveVector_eq_response hs, map_smul, coefficient_response hs]
  norm_num

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Map the primitive coordinate to a candidate vector C. This constructs
a map, not an intertwining law or a geometric identification. -/
-- Review role: SUPPORT | PrimitiveBracketIdentification.identification
def identification (s : State compact Index) (C : V) : Vec →ₗ[ℝ] V :=
  (primitiveCoefficient s).smulRight C

/-- The map sends the SAME actual primitive vector exactly to C. -/
-- Review role: MAIN | PrimitiveBracketIdentification.identification_primitive
theorem identification_primitive {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (C : V) :
    identification s C (primitiveVector s) = C := by
  change primitiveCoefficient s (primitiveVector s) • C = C
  rw [coefficient_primitive hs, one_smul]

/-- Nonvanishing of the image is exactly nonvanishing of the candidate
contraction; it does not follow from source nonvanishing alone. -/
-- Review role: MAIN | PrimitiveBracketIdentification.identification_nonzero_iff
theorem identification_nonzero_iff {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (C : V) :
    identification s C (primitiveVector s) ≠ 0 ↔ C ≠ 0 := by
  rw [identification_primitive hs]

/-- The exact remaining intertwining equation on the single primitive
vector, including an orientation reversal a = -1. -/
-- Review role: MAIN | PrimitiveBracketIdentification.intertwines_iff
theorem intertwines_iff {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (C : V)
    (U : Vec →ₗ[ℝ] Vec) (B : V →ₗ[ℝ] V) (a : ℝ)
    (ha : U (primitiveVector s) = a • primitiveVector s) :
    B (identification s C (primitiveVector s)) =
      identification s C (U (primitiveVector s)) ↔ B C = a • C := by
  rw [ha, map_smul, identification_primitive hs]

/-- If a candidate symmetry moves C out of its real line, no source
line-preserving transport can intertwine this constructed map on r. -/
-- Review role: MAIN | PrimitiveBracketIdentification.not_intertwines_of_moved_line
theorem not_intertwines_of_moved_line {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (C : V)
    (U : Vec →ₗ[ℝ] Vec) (B : V →ₗ[ℝ] V)
    (hline : U (primitiveVector s) ∈ Submodule.span ℝ {primitiveVector s})
    (hmoved : B C ∉ Submodule.span ℝ {C}) :
    B (identification s C (primitiveVector s)) ≠
      identification s C (U (primitiveVector s)) := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hline
  intro h
  have he := (intertwines_iff hs C U B a ha.symm).mp h
  exact hmoved (Submodule.mem_span_singleton.mpr ⟨a, he.symm⟩)

variable {n k : Type*} [Fintype n] [DecidableEq n]

/-- A nonzero candidate bracket operator supplies the missing TARGET
nonvanishing, by its own positive contraction energy. -/
-- Review role: MAIN | PrimitiveBracketIdentification.bracket_identification_nonzero
theorem bracket_identification_nonzero {s : State compact Index}
    (hs : GluedAdmitted compact Index s)
    (beta : (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] (k → ℝ))
    (ell : (k → ℝ) →ₗ[ℝ] ℝ) (hQ : bracketOperator beta ell ≠ 0) :
    identification s (contraction beta (bracketOperator beta ell))
      (primitiveVector s) ≠ 0 := by
  rw [identification_primitive hs]
  exact contraction_nonzero_of_bracketOperator beta ell hQ

/-- First identify the literal produced section limit, then apply J.
There is no differentiation through the abstract topological limit. -/
-- Review role: BRIDGE | PrimitiveBracketIdentification.identification_of_limit
theorem identification_of_limit
    [TopologicalSpace (Kernel × State compact (Option Index))]
    [T2Space (Kernel × State compact (Option Index))]
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (C : V)
    {y : Kernel × State compact (Option Index)}
    (hlim : (presentations compact (Option Index)).StableAt atTop (enrich s) y) :
    identification s C (primitiveReadout y) = C := by
  rw [primitiveReadout_of_limit hs hlim, identification_primitive hs]

end Drk.FPL.PrimitiveBracketIdentification
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
