import Drk.Papers.Common.Reproduction
import Drk.Upstream.Analysis.Complex.UnitBall
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar-Obstruction Rigidity: Spherical Average

This file isolates the angular algebra behind SOR.3.  The cutoff-limit theorem
constructs `SphericalMomentSystem` from actual sphere/contact integrals.
Mathlib's `MeasurePreserving.integral_comp'` turns measure-preserving
coordinate symmetries into equal coordinate moments; after that, the cleared
average identity is purely finite-dimensional symmetry.
-/

namespace Drk
namespace ScalarObstructionRigidity

open scoped Topology Asymptotics Pointwise

open Filter MeasureTheory

universe u v

/-- The standard boundary sphere in `ℂ^n`, using mathlib's metric sphere. -/
abbrev ComplexBoundarySphere (n : Nat) :=
  Metric.sphere (0 : Upstream.ComplexCoordinateSpace n) 1

/-- The sphere/contact measure induced from an ambient measure by mathlib's
polar-coordinate construction.  The intended specialization is an additive Haar
measure on `ℂ^n`, giving the standard contact-volume measure on the boundary
sphere. -/
noncomputable def complexBoundarySphereMeasure (n : Nat)
    (μ : Measure (Upstream.ComplexCoordinateSpace n)) :
    Measure (ComplexBoundarySphere n) :=
  μ.toSphere

/-- The product measure on the ambient coordinate space `ℂ^n` with the same
one-dimensional factor measure on every coordinate.

This is the right invariant source for coordinate-swap symmetry: permuting
coordinates only reindexes identical factors.  The standard product-volume
case is obtained by taking the one-dimensional factor to be complex Lebesgue
measure. -/
noncomputable def complexCoordinateProductMeasure (n : Nat) (ν : Measure Complex) :
    Measure (Upstream.ComplexCoordinateSpace n) :=
  Measure.pi fun _ : Fin n => ν

/-- The `i`th coordinate-square moment on the standard complex boundary sphere. -/
noncomputable def complexSphereCoordinateMoment {n : Nat} (i : Fin n)
    (z : ComplexBoundarySphere n) : Complex :=
  (Complex.normSq ((z : Upstream.ComplexCoordinateSpace n) i) : Complex)

/-- The total coordinate-square moment on the standard complex boundary sphere. -/
noncomputable def complexSphereTotalMoment {n : Nat} (z : ComplexBoundarySphere n) :
    Complex :=
  ∑ i, complexSphereCoordinateMoment (n := n) i z

/-- The ambient coordinate permutation on `ℂ^n`.

This is the measurable-equivalence version of `z ↦ fun k => z (σ k)`.  It is
kept separate from the sphere map so that measure-preservation of `μ.toSphere`
can be reduced to measure-preservation of the ambient measure `μ`. -/
noncomputable def coordinatePermutationAmbientMeasurableEquiv {n : Nat}
    (σ : Equiv.Perm (Fin n)) :
    Upstream.ComplexCoordinateSpace n ≃ᵐ Upstream.ComplexCoordinateSpace n :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin n => Complex) σ.symm

@[simp]
theorem coordinatePermutationAmbientMeasurableEquiv_apply {n : Nat}
    (σ : Equiv.Perm (Fin n)) (z : Upstream.ComplexCoordinateSpace n) (k : Fin n) :
    coordinatePermutationAmbientMeasurableEquiv σ z k = z (σ k) := by
  change (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Complex) σ.symm z) k = z (σ k)
  simpa using
    (MeasurableEquiv.piCongrLeft_apply_apply
      (e := σ.symm) (β := fun _ : Fin n => Complex) (x := z) (i := σ k))

@[simp]
theorem coordinatePermutationAmbientMeasurableEquiv_symm_apply {n : Nat}
    (σ : Equiv.Perm (Fin n)) (z : Upstream.ComplexCoordinateSpace n) (k : Fin n) :
    (coordinatePermutationAmbientMeasurableEquiv σ).symm z k = z (σ.symm k) := by
  change ((Equiv.piCongrLeft (fun _ : Fin n => Complex) σ.symm).symm z) k =
    z (σ.symm k)
  simp

/-- Ambient coordinate permutations preserve identical-factor product measures. -/
theorem coordinatePermutationAmbient_productMeasure_preserving {n : Nat}
    (ν : Measure Complex) [SigmaFinite ν] (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (coordinatePermutationAmbientMeasurableEquiv σ)
      (complexCoordinateProductMeasure n ν) (complexCoordinateProductMeasure n ν) := by
  simpa [coordinatePermutationAmbientMeasurableEquiv, complexCoordinateProductMeasure] using
    (MeasureTheory.measurePreserving_piCongrLeft
      (α := fun _ : Fin n => Complex)
      (μ := fun _ : Fin n => ν) σ.symm)

/-- Permute coordinates on the standard complex boundary sphere.

This is the concrete pointwise symmetry used in SOR.3.  It preserves the sphere
because the product norm on `Fin n -> ℂ` is invariant under reindexing. -/
noncomputable def coordinatePermutationSphereMap {n : Nat} (σ : Equiv.Perm (Fin n))
    (z : ComplexBoundarySphere n) : ComplexBoundarySphere n :=
  ⟨fun k => (z : Upstream.ComplexCoordinateSpace n) (σ k), by
    have hz : ‖(z : Upstream.ComplexCoordinateSpace n)‖ = 1 := by
      have hz' : dist (z : Upstream.ComplexCoordinateSpace n) 0 = 1 := z.property
      rw [dist_eq_norm] at hz'
      convert hz' using 1
      simp
    have hnorm :
        ‖(fun k => (z : Upstream.ComplexCoordinateSpace n) (σ k))‖ =
          ‖(z : Upstream.ComplexCoordinateSpace n)‖ := by
      have hsup :
          (Finset.univ.sup fun b => ‖(z : Upstream.ComplexCoordinateSpace n) (σ b)‖₊) =
            (Finset.univ.sup fun b => ‖(z : Upstream.ComplexCoordinateSpace n) b‖₊) := by
        calc
          (Finset.univ.sup fun b => ‖(z : Upstream.ComplexCoordinateSpace n) (σ b)‖₊) =
              ((Finset.univ.image σ).sup fun b =>
                ‖(z : Upstream.ComplexCoordinateSpace n) b‖₊) := by
            rw [Finset.sup_image]
            rfl
          _ = (Finset.univ.sup fun b => ‖(z : Upstream.ComplexCoordinateSpace n) b‖₊) := by
            simp
      rw [Pi.norm_def, Pi.norm_def]
      exact congrArg (fun x : NNReal => (x : ℝ)) hsup
    simp [ComplexBoundarySphere, hnorm, hz]⟩

@[simp]
theorem coordinatePermutationSphereMap_apply {n : Nat} (σ : Equiv.Perm (Fin n))
    (z : ComplexBoundarySphere n) (k : Fin n) :
    (coordinatePermutationSphereMap σ z : Upstream.ComplexCoordinateSpace n) k =
      (z : Upstream.ComplexCoordinateSpace n) (σ k) :=
  rfl

/-- Coordinate permutations are equivalences of the standard complex boundary sphere. -/
noncomputable def coordinatePermutationSphereEquiv {n : Nat} (σ : Equiv.Perm (Fin n)) :
    ComplexBoundarySphere n ≃ ComplexBoundarySphere n where
  toFun := coordinatePermutationSphereMap σ
  invFun := coordinatePermutationSphereMap σ.symm
  left_inv := by
    intro z
    ext k
    simp [coordinatePermutationSphereMap]
  right_inv := by
    intro z
    ext k
    simp [coordinatePermutationSphereMap]

/-- Coordinate permutations are measurable equivalences of the standard complex
boundary sphere. -/
noncomputable def coordinatePermutationSphereMeasurableEquiv {n : Nat}
    (σ : Equiv.Perm (Fin n)) :
    ComplexBoundarySphere n ≃ᵐ ComplexBoundarySphere n where
  toEquiv := coordinatePermutationSphereEquiv σ
  measurable_toFun := by
    unfold coordinatePermutationSphereEquiv coordinatePermutationSphereMap
    apply Continuous.measurable
    apply Continuous.subtype_mk
    · apply continuous_pi
      intro k
      exact (continuous_apply (σ k)).comp continuous_subtype_val
  measurable_invFun := by
    unfold coordinatePermutationSphereEquiv coordinatePermutationSphereMap
    apply Continuous.measurable
    apply Continuous.subtype_mk
    · apply continuous_pi
      intro k
      exact (continuous_apply (σ.symm k)).comp continuous_subtype_val

/-- Swap two coordinates on the standard complex boundary sphere. -/
noncomputable def coordinateSwapSphereMeasurableEquiv {n : Nat} (i j : Fin n) :
    ComplexBoundarySphere n ≃ᵐ ComplexBoundarySphere n :=
  coordinatePermutationSphereMeasurableEquiv (Equiv.swap i j)

/-- The coordinate swap carries the `j`th coordinate-square moment to the
`i`th coordinate-square moment. -/
theorem coordinateSwapSphere_coordinateMoment {n : Nat} (i j : Fin n)
    (z : ComplexBoundarySphere n) :
    complexSphereCoordinateMoment (n := n) j
        (coordinateSwapSphereMeasurableEquiv i j z) =
      complexSphereCoordinateMoment (n := n) i z := by
  simp [coordinateSwapSphereMeasurableEquiv, coordinatePermutationSphereMeasurableEquiv,
    coordinatePermutationSphereEquiv, coordinatePermutationSphereMap,
    complexSphereCoordinateMoment]

/-- The cone over the preimage of a spherical coordinate permutation is the
ambient preimage of the cone over the target set. -/
theorem coordinatePermutationSphere_cone_preimage {n : Nat}
    (σ : Equiv.Perm (Fin n)) (s : Set (ComplexBoundarySphere n)) :
    Set.Ioo (0 : ℝ) 1 •
        (Subtype.val '' ((coordinatePermutationSphereMeasurableEquiv σ) ⁻¹' s)) =
      (coordinatePermutationAmbientMeasurableEquiv σ) ⁻¹'
        (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · intro hx
    rw [Set.mem_smul] at hx
    change coordinatePermutationAmbientMeasurableEquiv σ x ∈
      Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)
    rw [Set.mem_smul]
    rcases hx with ⟨r, hr, y, hy, hxy⟩
    rcases hy with ⟨z, hz, rfl⟩
    refine ⟨r, hr, (coordinatePermutationSphereMeasurableEquiv σ z :
      Upstream.ComplexCoordinateSpace n), ?_, ?_⟩
    · exact ⟨coordinatePermutationSphereMeasurableEquiv σ z, hz, rfl⟩
    · rw [← hxy]
      ext k
      rw [coordinatePermutationAmbientMeasurableEquiv_apply]
      simp [coordinatePermutationSphereMeasurableEquiv, coordinatePermutationSphereEquiv,
        coordinatePermutationSphereMap]
  · intro hx
    change coordinatePermutationAmbientMeasurableEquiv σ x ∈
      Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s) at hx
    rw [Set.mem_smul] at hx
    rw [Set.mem_smul]
    rcases hx with ⟨r, hr, y, hy, hxy⟩
    rcases hy with ⟨z, hz, rfl⟩
    refine ⟨r, hr, ((coordinatePermutationSphereMeasurableEquiv σ).symm z :
      Upstream.ComplexCoordinateSpace n), ?_, ?_⟩
    · exact ⟨(coordinatePermutationSphereMeasurableEquiv σ).symm z, by
        simpa using hz, rfl⟩
    · have hx_eq :
          x = (coordinatePermutationAmbientMeasurableEquiv σ).symm
              (r • (z : Upstream.ComplexCoordinateSpace n)) := by
        rw [hxy]
        simp
      rw [hx_eq]
      ext k
      rw [coordinatePermutationAmbientMeasurableEquiv_symm_apply]
      simp [coordinatePermutationSphereMeasurableEquiv, coordinatePermutationSphereEquiv,
        coordinatePermutationSphereMap]

/-- If the ambient measure is invariant under a coordinate permutation, then
the induced `toSphere` measure is invariant under the corresponding spherical
coordinate permutation. -/
theorem coordinatePermutationSphere_measurePreserving_of_ambient
    {n : Nat} {μ : Measure (Upstream.ComplexCoordinateSpace n)}
    (σ : Equiv.Perm (Fin n))
    (hμ : Measure.map (coordinatePermutationAmbientMeasurableEquiv σ) μ = μ) :
    MeasurePreserving (coordinatePermutationSphereMeasurableEquiv σ)
      (complexBoundarySphereMeasure n μ) (complexBoundarySphereMeasure n μ) := by
  refine ⟨(coordinatePermutationSphereMeasurableEquiv σ).measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (coordinatePermutationSphereMeasurableEquiv σ).measurable hs]
  have hpre :
      MeasurableSet ((coordinatePermutationSphereMeasurableEquiv σ) ⁻¹' s) :=
    (coordinatePermutationSphereMeasurableEquiv σ).measurable hs
  rw [complexBoundarySphereMeasure, Measure.toSphere_apply' μ hpre,
    Measure.toSphere_apply' μ hs]
  have hmeasure :
      μ (Set.Ioo (0 : ℝ) 1 •
          (Subtype.val '' ((coordinatePermutationSphereMeasurableEquiv σ) ⁻¹' s))) =
        μ (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    rw [coordinatePermutationSphere_cone_preimage σ s]
    exact (show
      MeasurePreserving (coordinatePermutationAmbientMeasurableEquiv σ) μ μ from
        ⟨(coordinatePermutationAmbientMeasurableEquiv σ).measurable, hμ⟩
      ).measure_preimage_equiv (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s))
  exact congrArg
    (fun t : ENNReal =>
      (Module.finrank ℝ (Upstream.ComplexCoordinateSpace n) : ENNReal) * t)
    hmeasure

/-- Coordinate permutations preserve the `toSphere` measure induced by an
identical-factor product measure on the ambient coordinate space. -/
theorem coordinatePermutationSphere_productMeasure_measurePreserving {n : Nat}
    (ν : Measure Complex) [SigmaFinite ν] (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (coordinatePermutationSphereMeasurableEquiv σ)
      (complexBoundarySphereMeasure n (complexCoordinateProductMeasure n ν))
      (complexBoundarySphereMeasure n (complexCoordinateProductMeasure n ν)) :=
  coordinatePermutationSphere_measurePreserving_of_ambient σ
    (coordinatePermutationAmbient_productMeasure_preserving ν σ).map_eq

/-- Coordinate swaps preserve the `toSphere` measure induced by an
identical-factor product measure on the ambient coordinate space. -/
theorem coordinateSwapSphere_productMeasure_measurePreserving {n : Nat}
    (ν : Measure Complex) [SigmaFinite ν] (i j : Fin n) :
    MeasurePreserving (coordinateSwapSphereMeasurableEquiv i j)
      (complexBoundarySphereMeasure n (complexCoordinateProductMeasure n ν))
      (complexBoundarySphereMeasure n (complexCoordinateProductMeasure n ν)) :=
  coordinatePermutationSphere_productMeasure_measurePreserving ν (Equiv.swap i j)

/-- Coordinate-square moment data for an invariant spherical measure.

`coordinate_eq` is the symmetry input: all coordinate-square moments agree.
`total_eq_sum` is the identity that the total square norm moment is the sum of
the coordinate-square moments.
-/
structure SphericalMomentSystem (n : Nat) where
  coordinateMoment : Fin n -> Complex
  totalMoment : Complex
  coordinate_eq : ∀ i j : Fin n, coordinateMoment i = coordinateMoment j
  total_eq_sum : totalMoment = ∑ i, coordinateMoment i

namespace SphericalMomentSystem

variable {n : Nat} (S : SphericalMomentSystem n)

/-- All coordinate moments equal any selected coordinate moment. -/
theorem sum_coordinate_eq_card_mul (i : Fin n) :
    (∑ j, S.coordinateMoment j) = (n : Complex) * S.coordinateMoment i := by
  calc
    (∑ j, S.coordinateMoment j) = ∑ _j : Fin n, S.coordinateMoment i := by
      refine Finset.sum_congr rfl ?_
      intro j _
      exact S.coordinate_eq j i
    _ = (Fintype.card (Fin n) : Complex) * S.coordinateMoment i := by
      simp
    _ = (n : Complex) * S.coordinateMoment i := by
      simp

/-- Cleared form of the spherical coordinate average:
`n * coordinateMoment = totalMoment`. -/
theorem cleared_coordinate_average (i : Fin n) :
    (n : Complex) * S.coordinateMoment i = S.totalMoment := by
  rw [S.total_eq_sum, S.sum_coordinate_eq_card_mul i]

/-- Symmetric version of `cleared_coordinate_average`. -/
theorem coordinate_average_mul_comm (i : Fin n) :
    S.coordinateMoment i * (n : Complex) = S.totalMoment := by
  rw [mul_comm]
  exact S.cleared_coordinate_average i

end SphericalMomentSystem

/-- Integral data that produces a spherical moment system.

This is the bridge needed for the analytic SOR.3 proof: once the actual
sphere/contact measure supplies integrable coordinate-square functions, equal
coordinate moments, and the pointwise total-square identity, the angular moment
system follows.
-/
structure IntegralSphericalMomentData (α : Type u) [MeasurableSpace α]
    (μ : Measure α) (n : Nat) where
  coordinate : Fin n -> α -> Complex
  total : α -> Complex
  coordinate_integrable : ∀ i : Fin n, Integrable (coordinate i) μ
  total_integrable : Integrable total μ
  coordinate_integral_eq :
    ∀ i j : Fin n, (∫ x, coordinate i x ∂μ) = ∫ x, coordinate j x ∂μ
  total_ae_eq_sum : total =ᵐ[μ] fun x => ∑ i, coordinate i x

namespace IntegralSphericalMomentData

variable {α : Type u} [MeasurableSpace α] {μ : Measure α} {n : Nat}
    (D : IntegralSphericalMomentData α μ n)

/-- The integral of the total moment equals the sum of coordinate moments. -/
theorem total_integral_eq_sum_coordinate_integrals :
    (∫ x, D.total x ∂μ) = ∑ i, ∫ x, D.coordinate i x ∂μ := by
  calc
    (∫ x, D.total x ∂μ) =
        ∫ x, (∑ i, D.coordinate i x) ∂μ := by
      exact integral_congr_ae D.total_ae_eq_sum
    _ = ∑ i, ∫ x, D.coordinate i x ∂μ := by
      simpa using
        (integral_finset_sum (s := Finset.univ)
          (f := fun i x => D.coordinate i x)
          (μ := μ) (fun i _ => D.coordinate_integrable i))

/-- Construct the abstract spherical moment system from actual integral data. -/
noncomputable def toSphericalMomentSystem : SphericalMomentSystem n where
  coordinateMoment := fun i => ∫ x, D.coordinate i x ∂μ
  totalMoment := ∫ x, D.total x ∂μ
  coordinate_eq := D.coordinate_integral_eq
  total_eq_sum := D.total_integral_eq_sum_coordinate_integrals

/-- The integral version of the cleared spherical coordinate average. -/
theorem cleared_coordinate_average (i : Fin n) :
    (n : Complex) * (∫ x, D.coordinate i x ∂μ) = ∫ x, D.total x ∂μ :=
  D.toSphericalMomentSystem.cleared_coordinate_average i

end IntegralSphericalMomentData

/-- Integral spherical moment data with coordinate symmetries.

This packages the common analytic situation for a spherical/contact measure:
for any pair of coordinates there is a measure-preserving measurable
equivalence carrying the `j`th coordinate moment to the `i`th coordinate moment.
Mathlib then supplies equality of the corresponding Bochner integrals via
`MeasurePreserving.integral_comp'`.
-/
structure SymmetricIntegralSphericalMomentData (α : Type u) [MeasurableSpace α]
    (μ : Measure α) (n : Nat) where
  coordinate : Fin n -> α -> Complex
  total : α -> Complex
  coordinate_integrable : ∀ i : Fin n, Integrable (coordinate i) μ
  total_integrable : Integrable total μ
  symmetry : Fin n -> Fin n -> α ≃ᵐ α
  symmetry_measurePreserving :
    ∀ i j : Fin n, MeasurePreserving (symmetry i j) μ μ
  coordinate_comp_symmetry :
    ∀ i j : Fin n, (fun x => coordinate j (symmetry i j x)) =ᵐ[μ] coordinate i
  total_ae_eq_sum : total =ᵐ[μ] fun x => ∑ i, coordinate i x

namespace SymmetricIntegralSphericalMomentData

variable {α : Type u} [MeasurableSpace α] {μ : Measure α} {n : Nat}
    (D : SymmetricIntegralSphericalMomentData α μ n)

/-- Measure-preserving coordinate symmetries imply equality of coordinate moments. -/
theorem coordinate_integral_eq (i j : Fin n) :
    (∫ x, D.coordinate i x ∂μ) = ∫ x, D.coordinate j x ∂μ := by
  calc
    (∫ x, D.coordinate i x ∂μ) =
        ∫ x, D.coordinate j (D.symmetry i j x) ∂μ := by
      exact integral_congr_ae (D.coordinate_comp_symmetry i j).symm
    _ = ∫ x, D.coordinate j x ∂μ := by
      simpa using (D.symmetry_measurePreserving i j).integral_comp' (D.coordinate j)

/-- Forget coordinate symmetries after using them to produce equal coordinate moments. -/
noncomputable def toIntegralSphericalMomentData : IntegralSphericalMomentData α μ n where
  coordinate := D.coordinate
  total := D.total
  coordinate_integrable := D.coordinate_integrable
  total_integrable := D.total_integrable
  coordinate_integral_eq := D.coordinate_integral_eq
  total_ae_eq_sum := D.total_ae_eq_sum

/-- Cleared spherical average from measure-preserving coordinate symmetries. -/
theorem cleared_coordinate_average (i : Fin n) :
    (n : Complex) * (∫ x, D.coordinate i x ∂μ) = ∫ x, D.total x ∂μ :=
  D.toIntegralSphericalMomentData.cleared_coordinate_average i

end SymmetricIntegralSphericalMomentData

/-- Actual SOR.3 sphere/contact data on the standard boundary sphere in `ℂ^n`.

The measure is no longer abstract: it is `μ.toSphere`, mathlib's
polar-coordinate sphere measure induced by an ambient measure on `ℂ^n`.  The
moment functions are also fixed to the coordinate-square functions.  Coordinate
transport is proved pointwise, and for the standard ambient product-volume
measure the coordinate-swap preservation of `μ.toSphere` is supplied below by
lifting mathlib's ambient coordinate-permutation volume preservation.
-/
structure ComplexSphereContactMomentData (n : Nat)
    (μ : Measure (Upstream.ComplexCoordinateSpace n)) where
  coordinate_integrable :
    ∀ i : Fin n,
      Integrable (complexSphereCoordinateMoment (n := n) i)
        (complexBoundarySphereMeasure n μ)
  symmetry : Fin n -> Fin n -> ComplexBoundarySphere n ≃ᵐ ComplexBoundarySphere n
  symmetry_measurePreserving :
    ∀ i j : Fin n,
      MeasurePreserving (symmetry i j)
        (complexBoundarySphereMeasure n μ) (complexBoundarySphereMeasure n μ)
  coordinate_comp_symmetry :
    ∀ i j : Fin n,
      (fun z => complexSphereCoordinateMoment (n := n) j (symmetry i j z))
        =ᵐ[complexBoundarySphereMeasure n μ]
          complexSphereCoordinateMoment (n := n) i

namespace ComplexSphereContactMomentData

variable {n : Nat} {μ : Measure (Upstream.ComplexCoordinateSpace n)}

/-- Build actual sphere/contact moment data from integrability plus
measure-preservation of the canonical coordinate swaps.

The coordinate transport identity is no longer an extra input: it follows
pointwise from `coordinateSwapSphere_coordinateMoment`. -/
noncomputable def ofCoordinateSwapMeasurePreserving
    (coordinate_integrable :
      ∀ i : Fin n,
        Integrable (complexSphereCoordinateMoment (n := n) i)
          (complexBoundarySphereMeasure n μ))
    (swap_measurePreserving :
      ∀ i j : Fin n,
        MeasurePreserving (coordinateSwapSphereMeasurableEquiv i j)
          (complexBoundarySphereMeasure n μ) (complexBoundarySphereMeasure n μ)) :
    ComplexSphereContactMomentData n μ where
  coordinate_integrable := coordinate_integrable
  symmetry := fun i j => coordinateSwapSphereMeasurableEquiv i j
  symmetry_measurePreserving := swap_measurePreserving
  coordinate_comp_symmetry := fun i j =>
    ae_of_all _ fun z => coordinateSwapSphere_coordinateMoment i j z

/-- Build contact moment data for a boundary measure induced by an
identical-factor ambient product measure.  The coordinate-swap
measure-preservation input is supplied by the ambient product-measure
invariance of coordinate permutations. -/
noncomputable def ofProductMeasureCoordinateSwaps
    (ν : Measure Complex) [SigmaFinite ν]
    (coordinate_integrable :
      ∀ i : Fin n,
        Integrable (complexSphereCoordinateMoment (n := n) i)
          (complexBoundarySphereMeasure n (complexCoordinateProductMeasure n ν))) :
    ComplexSphereContactMomentData n (complexCoordinateProductMeasure n ν) :=
  ofCoordinateSwapMeasurePreserving coordinate_integrable
    (fun i j => coordinateSwapSphere_productMeasure_measurePreserving ν i j)

/-- The fixed total moment is integrable because it is a finite sum of the
integrable coordinate moments. -/
theorem total_integrable (D : ComplexSphereContactMomentData n μ) :
    Integrable (complexSphereTotalMoment (n := n)) (complexBoundarySphereMeasure n μ) := by
  rcases D with ⟨hcoord, _symmetry, _symmetry_measurePreserving, _coordinate_comp_symmetry⟩
  simpa [complexSphereTotalMoment] using
    (integrable_finset_sum (s := Finset.univ)
      (f := fun i z => complexSphereCoordinateMoment (n := n) i z)
      (μ := complexBoundarySphereMeasure n μ)
      (fun i _hi => hcoord i))

/-- Convert the standard sphere/contact data into the generic symmetric
integral moment package. -/
noncomputable def toSymmetricIntegralSphericalMomentData
    (D : ComplexSphereContactMomentData n μ) :
    SymmetricIntegralSphericalMomentData
      (ComplexBoundarySphere n) (complexBoundarySphereMeasure n μ) n where
  coordinate := fun i => complexSphereCoordinateMoment (n := n) i
  total := complexSphereTotalMoment (n := n)
  coordinate_integrable := by
    rcases D with ⟨hcoord, _symmetry, _symmetry_measurePreserving, _coordinate_comp_symmetry⟩
    exact hcoord
  total_integrable := total_integrable D
  symmetry := by
    rcases D with ⟨_hcoord, symmetry, _symmetry_measurePreserving, _coordinate_comp_symmetry⟩
    exact symmetry
  symmetry_measurePreserving := by
    rcases D with ⟨_hcoord, _symmetry, symmetry_measurePreserving, _coordinate_comp_symmetry⟩
    exact symmetry_measurePreserving
  coordinate_comp_symmetry := by
    rcases D with ⟨_hcoord, _symmetry, _symmetry_measurePreserving, coordinate_comp_symmetry⟩
    exact coordinate_comp_symmetry
  total_ae_eq_sum := ae_of_all _ fun _z => rfl

/-- Contact-invariant coordinate symmetries give equality of the actual
coordinate-square sphere moments. -/
theorem coordinate_integral_eq (D : ComplexSphereContactMomentData n μ) (i j : Fin n) :
    (∫ z, complexSphereCoordinateMoment (n := n) i z
        ∂complexBoundarySphereMeasure n μ) =
      ∫ z, complexSphereCoordinateMoment (n := n) j z
        ∂complexBoundarySphereMeasure n μ :=
  (toSymmetricIntegralSphericalMomentData D).coordinate_integral_eq i j

/-- The cleared spherical average on the actual boundary sphere/contact measure. -/
theorem cleared_coordinate_average (D : ComplexSphereContactMomentData n μ) (i : Fin n) :
    (n : Complex) *
        (∫ z, complexSphereCoordinateMoment (n := n) i z
          ∂complexBoundarySphereMeasure n μ) =
      ∫ z, complexSphereTotalMoment (n := n) z
        ∂complexBoundarySphereMeasure n μ :=
  (toSymmetricIntegralSphericalMomentData D).cleared_coordinate_average i

end ComplexSphereContactMomentData

/-- Boundary-layer cutoff moment data for the singular SOR.3 cutoff measure.

The paper's Lemma 3 does not say that the cutoff moments themselves converge.
Instead, after division by a common boundary blow-up scale, the coordinate and
total moments converge to the corresponding boundary sphere/contact moments
times one common nonzero boundary coefficient.
-/
structure BoundaryLayerCutoffMomentData {ι : Type v} (l : Filter ι) (n : Nat)
    (μ : Measure (Upstream.ComplexCoordinateSpace n))
    (D : ComplexSphereContactMomentData n μ) (i : Fin n) where
  cutoffCoordinateMoment : ι -> Complex
  cutoffTotalMoment : ι -> Complex
  normalizer : ι -> Complex
  boundaryCoefficient : Complex
  boundaryCoefficient_ne_zero : boundaryCoefficient ≠ 0
  coordinate_boundary_tendsto :
    Tendsto (fun k => cutoffCoordinateMoment k / normalizer k) l
      (𝓝 (boundaryCoefficient *
        (∫ z, complexSphereCoordinateMoment (n := n) i z
          ∂complexBoundarySphereMeasure n μ)))
  total_boundary_tendsto :
    Tendsto (fun k => cutoffTotalMoment k / normalizer k) l
      (𝓝 (boundaryCoefficient *
        (∫ z, complexSphereTotalMoment (n := n) z
          ∂complexBoundarySphereMeasure n μ)))

/-- Paper-facing name for the boundary cutoff obstruction measure package used
in SOR.3.  The data is the same as `BoundaryLayerCutoffMomentData`: coordinate
and total cutoff moments with a common boundary-layer normalizer. -/
abbrev CutoffObstructionMeasure {ι : Type v} (l : Filter ι) (n : Nat)
    (μ : Measure (Upstream.ComplexCoordinateSpace n))
    (D : ComplexSphereContactMomentData n μ) (i : Fin n) :=
  BoundaryLayerCutoffMomentData l n μ D i

namespace BoundaryLayerCutoffMomentData

variable {ι : Type v} {l : Filter ι} {n : Nat}
    {μ : Measure (Upstream.ComplexCoordinateSpace n)}
    {D : ComplexSphereContactMomentData n μ} {i : Fin n}
    (B : BoundaryLayerCutoffMomentData l n μ D i)

/-- The coordinate angular moment selected by the boundary-layer model. -/
noncomputable def coordinateAngularMoment
    (_B : BoundaryLayerCutoffMomentData l n μ D i) : Complex :=
  ∫ z, complexSphereCoordinateMoment (n := n) i z ∂complexBoundarySphereMeasure n μ

/-- The total angular moment selected by the boundary-layer model. -/
noncomputable def totalAngularMoment
    (_B : BoundaryLayerCutoffMomentData l n μ D i) : Complex :=
  ∫ z, complexSphereTotalMoment (n := n) z ∂complexBoundarySphereMeasure n μ

/-- The normalized cleared SOR.3 cutoff defect tends to zero.

This is the boundary-layer form of the paper's cutoff moment calculation:
divide both divergent cutoff moments by the same blow-up scale, then the
ordinary spherical average identity cancels the leading term.
-/
theorem normalized_cleared_defect_tendsto_zero :
    Tendsto
      (fun k =>
        (n : Complex) * (B.cutoffCoordinateMoment k / B.normalizer k) -
          B.cutoffTotalMoment k / B.normalizer k)
      l (𝓝 0) := by
  have hcleared := ComplexSphereContactMomentData.cleared_coordinate_average D i
  have hzero :
      (n : Complex) *
          (B.boundaryCoefficient *
            (∫ z, complexSphereCoordinateMoment (n := n) i z
              ∂complexBoundarySphereMeasure n μ)) -
        B.boundaryCoefficient *
          (∫ z, complexSphereTotalMoment (n := n) z
            ∂complexBoundarySphereMeasure n μ) = 0 := by
    rw [← hcleared]
    ring
  have hlim :=
    (B.coordinate_boundary_tendsto.const_mul (n : Complex)).sub
      B.total_boundary_tendsto
  rw [hzero] at hlim
  exact hlim

/-- The same boundary-layer cancellation with the common normalizer factored
outside the cleared defect. -/
theorem cleared_defect_div_normalizer_tendsto_zero :
    Tendsto
      (fun k =>
        ((n : Complex) * B.cutoffCoordinateMoment k - B.cutoffTotalMoment k) /
          B.normalizer k)
      l (𝓝 0) := by
  have hfun :
      (fun k =>
        ((n : Complex) * B.cutoffCoordinateMoment k - B.cutoffTotalMoment k) /
          B.normalizer k) =
        fun k =>
          (n : Complex) * (B.cutoffCoordinateMoment k / B.normalizer k) -
            B.cutoffTotalMoment k / B.normalizer k := by
    funext k
    simp only [div_eq_mul_inv]
    ring
  rw [hfun]
  exact B.normalized_cleared_defect_tendsto_zero

end BoundaryLayerCutoffMomentData

namespace CutoffObstructionMeasure

variable {ι : Type v} {l : Filter ι} {n : Nat}
    {μ : Measure (Upstream.ComplexCoordinateSpace n)}
    {D : ComplexSphereContactMomentData n μ} {i : Fin n}
    (B : CutoffObstructionMeasure l n μ D i)

/-- The paper-facing cutoff obstruction package closes the normalized cleared
SOR.3 defect. -/
theorem normalized_cleared_defect_tendsto_zero :
    Tendsto
      (fun k =>
        (n : Complex) * (B.cutoffCoordinateMoment k / B.normalizer k) -
          B.cutoffTotalMoment k / B.normalizer k)
      l (𝓝 0) :=
  BoundaryLayerCutoffMomentData.normalized_cleared_defect_tendsto_zero B

/-- The paper-facing cutoff obstruction package also closes the normalized
cleared defect with the common normalizer factored outside. -/
theorem cleared_defect_div_normalizer_tendsto_zero :
    Tendsto
      (fun k =>
        ((n : Complex) * B.cutoffCoordinateMoment k - B.cutoffTotalMoment k) /
          B.normalizer k)
      l (𝓝 0) :=
  BoundaryLayerCutoffMomentData.cleared_defect_div_normalizer_tendsto_zero B

end CutoffObstructionMeasure

/-- Scalar boundary-layer expansion for the radial coefficient.

This is the one-dimensional asymptotic shape extracted from Lemma 3 after polar
decomposition: the singular radial coefficient has a common leading term
`boundaryCoefficient * normalizer`, and the remaining term is negligible after
division by the same boundary blow-up normalizer.
-/
structure BoundaryLayerScalarAsymptoticData {ι : Type v} (l : Filter ι) where
  radialCoefficient : ι -> Complex
  normalizer : ι -> Complex
  boundaryCoefficient : Complex
  boundaryCoefficient_ne_zero : boundaryCoefficient ≠ 0
  remainder : ι -> Complex
  radialCoefficient_eq :
    ∀ᶠ k in l,
      radialCoefficient k = boundaryCoefficient * normalizer k + remainder k
  normalizer_ne_zero : ∀ᶠ k in l, normalizer k ≠ 0
  remainder_isLittleO : remainder =o[l] normalizer

namespace BoundaryLayerScalarAsymptoticData

variable {ι : Type v} {l : Filter ι} (A : BoundaryLayerScalarAsymptoticData l)

/-- The scalar boundary-layer expansion supplies the radial asymptotic needed
by the separated cutoff model. -/
theorem radial_boundary_tendsto :
    Tendsto (fun k => A.radialCoefficient k / A.normalizer k) l
      (𝓝 A.boundaryCoefficient) := by
  have hmain :
      Tendsto (fun k => A.boundaryCoefficient + A.remainder k / A.normalizer k) l
        (𝓝 (A.boundaryCoefficient + 0)) :=
    tendsto_const_nhds.add A.remainder_isLittleO.tendsto_div_nhds_zero
  have heq :
      (fun k => A.radialCoefficient k / A.normalizer k) =ᶠ[l]
        fun k => A.boundaryCoefficient + A.remainder k / A.normalizer k := by
    filter_upwards [A.radialCoefficient_eq, A.normalizer_ne_zero] with k hk hnormalizer
    rw [hk]
    field_simp [hnormalizer]
  rw [add_zero] at hmain
  exact hmain.congr' heq.symm

end BoundaryLayerScalarAsymptoticData

/-- The one-dimensional singular power-cutoff normalizer.

For a cutoff parameter `ε = 1 / k`, the integral of the model singular density
`t^(-d-1)` has leading blow-up proportional to `k^d`. -/
noncomputable def singularPowerCutoffNormalizer (d : Nat) (k : Nat) : Complex :=
  (k : Complex) ^ d

/-- Closed-form model for the one-dimensional singular cutoff integral.

This is the algebraic antiderivative output for the model density:
`C * ∫_ε^1 t^(-d-1) dt = (C / d) * (ε^(-d) - 1)`.  With `ε = 1 / k`,
the expression becomes `(C / d) * (k^d - 1)`.
-/
noncomputable def singularPowerCutoffCoefficient (d : Nat) (C : Complex)
    (k : Nat) : Complex :=
  (C / (d : Complex)) * (singularPowerCutoffNormalizer d k - 1)

namespace singularPowerCutoff

/-- The real one-dimensional singular density `t^(-d-1)`. -/
noncomputable def density (d : Nat) (t : ℝ) : ℝ :=
  t ^ (-(d : ℤ) - 1 : ℤ)

/-- The cutoff endpoint `ε = 1 / k`. -/
noncomputable def epsilon (k : Nat) : ℝ :=
  1 / (k : ℝ)

/-- FTC evaluation of the one-dimensional singular cutoff integral.

This is the formal version of
`∫_ε^1 t^(-d-1) dt = (ε^(-d) - 1) / d`, specialized to `ε = 1 / k`.
-/
theorem intervalIntegral_density_eq {d k : Nat} (hd : d ≠ 0) (hk : 1 ≤ k) :
    (∫ t in epsilon k..1, density d t) =
      ((k : ℝ) ^ d - 1) / (d : ℝ) := by
  have hkpos_nat : 0 < k := lt_of_lt_of_le Nat.zero_lt_one hk
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hkpos_nat
  have hεpos : 0 < epsilon k := one_div_pos.mpr hkpos
  have hεle : epsilon k ≤ 1 := by
    rw [epsilon, div_le_one hkpos]
    exact_mod_cast hk
  let F : ℝ -> ℝ := fun x => (-(1 / (d : ℝ))) * x ^ (-(d : ℤ))
  have hderiv :
      ∀ x ∈ Set.Ioo (epsilon k) 1, HasDerivAt F (density d x) x := by
    intro x hx
    have hxne : x ≠ 0 := ne_of_gt (lt_trans hεpos hx.1)
    have hz := hasDerivAt_zpow (-(d : ℤ)) x (Or.inl hxne)
    unfold F density
    convert hz.const_mul (-(1 / (d : ℝ))) using 1
    · field_simp [show (d : ℝ) ≠ 0 by exact_mod_cast hd]
      norm_num
  have hint : IntervalIntegrable (density d) MeasureTheory.volume (epsilon k) 1 := by
    unfold density
    apply intervalIntegral.intervalIntegrable_zpow
    right
    intro h0
    rw [Set.mem_uIcc] at h0
    rcases h0 with h0 | h0 <;> linarith
  have hcont : ContinuousOn F (Set.Icc (epsilon k) 1) := by
    unfold F
    exact continuousOn_const.mul
      (continuousOn_id.zpow₀ (-(d : ℤ)) fun x hx => Or.inl
        (ne_of_gt (lt_of_lt_of_le hεpos hx.1)))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (a := epsilon k) (b := 1) (f := F) (f' := density d)
    hεle hcont hderiv hint
  rw [hFTC]
  unfold F epsilon
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hkR : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  rw [one_zpow]
  simp
  field_simp [hdR, hkR]
  ring

/-- The closed-form coefficient is exactly the complex scalar multiple of the
one-dimensional interval integral. -/
theorem coefficient_eq_intervalIntegral {d k : Nat} (C : Complex)
    (hd : d ≠ 0) (hk : 1 ≤ k) :
    singularPowerCutoffCoefficient d C k =
      C * ((∫ t in epsilon k..1, density d t) : Complex) := by
  rw [intervalIntegral.integral_ofReal]
  rw [intervalIntegral_density_eq hd hk]
  simp [singularPowerCutoffCoefficient, singularPowerCutoffNormalizer]
  ring

/-- A bounded constant is negligible compared with the singular power
normalizer `k^d` for `d > 0`. -/
theorem constant_isLittleO_normalizer {d : Nat} (hd : d ≠ 0) (c : Complex) :
    (fun _k : Nat => c) =o[atTop] singularPowerCutoffNormalizer d := by
  exact Asymptotics.isLittleO_const_left.2 (Or.inr (by
    show Tendsto (fun k : Nat => ‖((k : Complex) ^ d)‖) atTop atTop
    have hreal : Tendsto (fun k : Nat => (k : ℝ) ^ d) atTop atTop := by
      exact (tendsto_pow_atTop hd).comp tendsto_natCast_atTop_atTop
    simpa [singularPowerCutoffNormalizer, norm_pow, Complex.norm_natCast] using hreal))

/-- The singular power normalizer is eventually nonzero. -/
theorem eventually_normalizer_ne_zero {d : Nat} :
    ∀ᶠ k in atTop, singularPowerCutoffNormalizer d k ≠ 0 := by
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact pow_ne_zero d (by
    exact_mod_cast Nat.ne_of_gt hk)

/-- The closed-form singular cutoff coefficient has the boundary-layer
expansion required by SOR.3.

The leading boundary coefficient is `C / d`; the remainder is the bounded
constant `-(C / d)`, hence little-o of the blow-up normalizer `k^d`.
-/
noncomputable def toBoundaryLayerScalarAsymptoticData {d : Nat} (C : Complex)
    (hd : d ≠ 0) (hC : C ≠ 0) :
    BoundaryLayerScalarAsymptoticData (ι := Nat) atTop where
  radialCoefficient := singularPowerCutoffCoefficient d C
  normalizer := singularPowerCutoffNormalizer d
  boundaryCoefficient := C / (d : Complex)
  boundaryCoefficient_ne_zero := by
    exact div_ne_zero hC (by exact_mod_cast hd)
  remainder := fun _k => -(C / (d : Complex))
  radialCoefficient_eq := by
    exact Eventually.of_forall fun k => by
      simp [singularPowerCutoffCoefficient, singularPowerCutoffNormalizer]
      ring
  normalizer_ne_zero := eventually_normalizer_ne_zero
  remainder_isLittleO := constant_isLittleO_normalizer hd (-(C / (d : Complex)))

/-- The normalized one-dimensional singular cutoff coefficient tends to its
boundary coefficient. -/
theorem radial_boundary_tendsto {d : Nat} {C : Complex}
    (hd : d ≠ 0) (hC : C ≠ 0) :
    Tendsto
      (fun k : Nat =>
        singularPowerCutoffCoefficient d C k /
          singularPowerCutoffNormalizer d k)
      atTop (𝓝 (C / (d : Complex))) :=
  (toBoundaryLayerScalarAsymptoticData C hd hC).radial_boundary_tendsto

end singularPowerCutoff

/-- Separated boundary-layer cutoff data after polar decomposition.

This is the concrete shape expected from the paper's cutoff: the angular
factors are fixed sphere/contact moments, while the radial cutoff contributes a
single singular scalar coefficient.  The one-dimensional singular cutoff above
supplies an explicit source of this scalar convergence; this structure keeps the
post-polar separated interface reusable for other cutoff models.
-/
structure SeparatedBoundaryLayerCutoffData {ι : Type v} (l : Filter ι) (n : Nat)
    (μ : Measure (Upstream.ComplexCoordinateSpace n))
    (D : ComplexSphereContactMomentData n μ) (i : Fin n) where
  radialCoefficient : ι -> Complex
  normalizer : ι -> Complex
  boundaryCoefficient : Complex
  boundaryCoefficient_ne_zero : boundaryCoefficient ≠ 0
  radial_boundary_tendsto :
    Tendsto (fun k => radialCoefficient k / normalizer k) l
      (𝓝 boundaryCoefficient)

namespace SeparatedBoundaryLayerCutoffData

variable {ι : Type v} {l : Filter ι} {n : Nat}
    {μ : Measure (Upstream.ComplexCoordinateSpace n)}
    {D : ComplexSphereContactMomentData n μ} {i : Fin n}
    (B : SeparatedBoundaryLayerCutoffData l n μ D i)

/-- The coordinate angular moment selected by the separated boundary-layer
model. -/
noncomputable def coordinateAngularMoment
    (_B : SeparatedBoundaryLayerCutoffData l n μ D i) : Complex :=
  ∫ z, complexSphereCoordinateMoment (n := n) i z ∂complexBoundarySphereMeasure n μ

/-- The total angular moment selected by the separated boundary-layer model. -/
noncomputable def totalAngularMoment
    (_B : SeparatedBoundaryLayerCutoffData l n μ D i) : Complex :=
  ∫ z, complexSphereTotalMoment (n := n) z ∂complexBoundarySphereMeasure n μ

/-- Convert a polar-separated boundary-layer calculation into the generic
boundary-layer cutoff moment package. -/
noncomputable def toBoundaryLayerCutoffMomentData :
    BoundaryLayerCutoffMomentData l n μ D i where
  cutoffCoordinateMoment := fun k => B.radialCoefficient k * coordinateAngularMoment B
  cutoffTotalMoment := fun k => B.radialCoefficient k * totalAngularMoment B
  normalizer := B.normalizer
  boundaryCoefficient := B.boundaryCoefficient
  boundaryCoefficient_ne_zero := B.boundaryCoefficient_ne_zero
  coordinate_boundary_tendsto := by
    simpa [coordinateAngularMoment, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (B.radial_boundary_tendsto.mul_const
        (∫ z, complexSphereCoordinateMoment (n := n) i z
          ∂complexBoundarySphereMeasure n μ))
  total_boundary_tendsto := by
    simpa [totalAngularMoment, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (B.radial_boundary_tendsto.mul_const
        (∫ z, complexSphereTotalMoment (n := n) z
          ∂complexBoundarySphereMeasure n μ))

/-- The converted cutoff package keeps the separated coordinate moment. -/
theorem toBoundaryLayerCutoffMomentData_cutoffCoordinateMoment (k : ι) :
    B.toBoundaryLayerCutoffMomentData.cutoffCoordinateMoment k =
      B.radialCoefficient k * coordinateAngularMoment B :=
  rfl

/-- The converted cutoff package keeps the separated total moment. -/
theorem toBoundaryLayerCutoffMomentData_cutoffTotalMoment (k : ι) :
    B.toBoundaryLayerCutoffMomentData.cutoffTotalMoment k =
      B.radialCoefficient k * totalAngularMoment B :=
  rfl

/-- The converted cutoff package keeps the separated normalizer. -/
theorem toBoundaryLayerCutoffMomentData_normalizer :
    B.toBoundaryLayerCutoffMomentData.normalizer = B.normalizer :=
  rfl

/-- The converted cutoff package keeps the common boundary coefficient. -/
theorem toBoundaryLayerCutoffMomentData_boundaryCoefficient :
    B.toBoundaryLayerCutoffMomentData.boundaryCoefficient =
      B.boundaryCoefficient :=
  rfl

/-- The converted cutoff package keeps the nonzero boundary coefficient
witness. -/
theorem toBoundaryLayerCutoffMomentData_boundaryCoefficient_ne_zero :
    B.toBoundaryLayerCutoffMomentData.boundaryCoefficient ≠ 0 :=
  B.boundaryCoefficient_ne_zero

/-- The separated boundary-layer calculation closes the normalized SOR.3 cutoff
defect. -/
theorem normalized_cleared_defect_tendsto_zero :
    Tendsto
      (fun k =>
        (n : Complex) *
            ((B.radialCoefficient k * coordinateAngularMoment B) /
              B.normalizer k) -
          (B.radialCoefficient k * totalAngularMoment B) / B.normalizer k)
      l (𝓝 0) :=
  B.toBoundaryLayerCutoffMomentData.normalized_cleared_defect_tendsto_zero

/-- The separated boundary-layer calculation also gives the normalized cleared
defect with the common normalizer factored outside. -/
theorem cleared_defect_div_normalizer_tendsto_zero :
    Tendsto
      (fun k =>
        ((n : Complex) *
              (B.radialCoefficient k * coordinateAngularMoment B) -
            B.radialCoefficient k * totalAngularMoment B) /
          B.normalizer k)
      l (𝓝 0) :=
  B.toBoundaryLayerCutoffMomentData.cleared_defect_div_normalizer_tendsto_zero

end SeparatedBoundaryLayerCutoffData

namespace BoundaryLayerScalarAsymptoticData

variable {ι : Type v} {l : Filter ι} (A : BoundaryLayerScalarAsymptoticData l)

/-- Use the scalar expansion as the radial input for the separated
boundary-layer cutoff model. -/
noncomputable def toSeparatedBoundaryLayerCutoffData {n : Nat}
    {μ : Measure (Upstream.ComplexCoordinateSpace n)}
    {D : ComplexSphereContactMomentData n μ} {i : Fin n} :
    SeparatedBoundaryLayerCutoffData l n μ D i where
  radialCoefficient := A.radialCoefficient
  normalizer := A.normalizer
  boundaryCoefficient := A.boundaryCoefficient
  boundaryCoefficient_ne_zero := A.boundaryCoefficient_ne_zero
  radial_boundary_tendsto := A.radial_boundary_tendsto

/-- The scalar-asymptotic conversion keeps the radial coefficient. -/
theorem toSeparatedBoundaryLayerCutoffData_radialCoefficient {n : Nat}
    {μ : Measure (Upstream.ComplexCoordinateSpace n)}
    {D : ComplexSphereContactMomentData n μ} {i : Fin n} :
    (A.toSeparatedBoundaryLayerCutoffData
      (n := n) (μ := μ) (D := D) (i := i)).radialCoefficient =
      A.radialCoefficient :=
  rfl

/-- The scalar-asymptotic conversion keeps the normalizer. -/
theorem toSeparatedBoundaryLayerCutoffData_normalizer {n : Nat}
    {μ : Measure (Upstream.ComplexCoordinateSpace n)}
    {D : ComplexSphereContactMomentData n μ} {i : Fin n} :
    (A.toSeparatedBoundaryLayerCutoffData
      (n := n) (μ := μ) (D := D) (i := i)).normalizer =
      A.normalizer :=
  rfl

/-- The scalar-asymptotic conversion keeps the boundary coefficient. -/
theorem toSeparatedBoundaryLayerCutoffData_boundaryCoefficient {n : Nat}
    {μ : Measure (Upstream.ComplexCoordinateSpace n)}
    {D : ComplexSphereContactMomentData n μ} {i : Fin n} :
    (A.toSeparatedBoundaryLayerCutoffData
      (n := n) (μ := μ) (D := D) (i := i)).boundaryCoefficient =
      A.boundaryCoefficient :=
  rfl

/-- The scalar-asymptotic conversion keeps the nonzero boundary coefficient
witness. -/
theorem toSeparatedBoundaryLayerCutoffData_boundaryCoefficient_ne_zero {n : Nat}
    {μ : Measure (Upstream.ComplexCoordinateSpace n)}
    {D : ComplexSphereContactMomentData n μ} {i : Fin n} :
    (A.toSeparatedBoundaryLayerCutoffData
      (n := n) (μ := μ) (D := D) (i := i)).boundaryCoefficient ≠ 0 :=
  A.boundaryCoefficient_ne_zero

/-- Use the scalar expansion as the full boundary-layer cutoff moment package
after the angular/contact data is supplied. -/
noncomputable def toBoundaryLayerCutoffMomentData {n : Nat}
    {μ : Measure (Upstream.ComplexCoordinateSpace n)}
    {D : ComplexSphereContactMomentData n μ} {i : Fin n} :
    BoundaryLayerCutoffMomentData l n μ D i :=
  (A.toSeparatedBoundaryLayerCutoffData
    (n := n) (μ := μ) (D := D) (i := i)).toBoundaryLayerCutoffMomentData

/-- The scalar-asymptotic cutoff package keeps the separated coordinate
moment formula. -/
theorem toBoundaryLayerCutoffMomentData_cutoffCoordinateMoment {n : Nat}
    {μ : Measure (Upstream.ComplexCoordinateSpace n)}
    {D : ComplexSphereContactMomentData n μ} {i : Fin n} (k : ι) :
    (A.toBoundaryLayerCutoffMomentData
      (n := n) (μ := μ) (D := D) (i := i)).cutoffCoordinateMoment k =
      A.radialCoefficient k *
        SeparatedBoundaryLayerCutoffData.coordinateAngularMoment
          (A.toSeparatedBoundaryLayerCutoffData
            (n := n) (μ := μ) (D := D) (i := i)) :=
  rfl

/-- The scalar-asymptotic cutoff package keeps the separated total moment
formula. -/
theorem toBoundaryLayerCutoffMomentData_cutoffTotalMoment {n : Nat}
    {μ : Measure (Upstream.ComplexCoordinateSpace n)}
    {D : ComplexSphereContactMomentData n μ} {i : Fin n} (k : ι) :
    (A.toBoundaryLayerCutoffMomentData
      (n := n) (μ := μ) (D := D) (i := i)).cutoffTotalMoment k =
      A.radialCoefficient k *
        SeparatedBoundaryLayerCutoffData.totalAngularMoment
          (A.toSeparatedBoundaryLayerCutoffData
            (n := n) (μ := μ) (D := D) (i := i)) :=
  rfl

/-- The scalar-asymptotic cutoff package keeps the scalar normalizer. -/
theorem toBoundaryLayerCutoffMomentData_normalizer {n : Nat}
    {μ : Measure (Upstream.ComplexCoordinateSpace n)}
    {D : ComplexSphereContactMomentData n μ} {i : Fin n} :
    (A.toBoundaryLayerCutoffMomentData
      (n := n) (μ := μ) (D := D) (i := i)).normalizer =
      A.normalizer :=
  rfl

/-- The scalar-asymptotic cutoff package keeps the scalar boundary
coefficient. -/
theorem toBoundaryLayerCutoffMomentData_boundaryCoefficient {n : Nat}
    {μ : Measure (Upstream.ComplexCoordinateSpace n)}
    {D : ComplexSphereContactMomentData n μ} {i : Fin n} :
    (A.toBoundaryLayerCutoffMomentData
      (n := n) (μ := μ) (D := D) (i := i)).boundaryCoefficient =
      A.boundaryCoefficient :=
  rfl

/-- The scalar-asymptotic cutoff package keeps the nonzero boundary
coefficient witness. -/
theorem toBoundaryLayerCutoffMomentData_boundaryCoefficient_ne_zero {n : Nat}
    {μ : Measure (Upstream.ComplexCoordinateSpace n)}
    {D : ComplexSphereContactMomentData n μ} {i : Fin n} :
    (A.toBoundaryLayerCutoffMomentData
      (n := n) (μ := μ) (D := D) (i := i)).boundaryCoefficient ≠ 0 :=
  A.boundaryCoefficient_ne_zero

/-- The scalar expansion closes the normalized SOR.3 cutoff defect after the
standard angular/contact average is supplied. -/
theorem normalized_cleared_defect_tendsto_zero {n : Nat}
    {μ : Measure (Upstream.ComplexCoordinateSpace n)}
    {D : ComplexSphereContactMomentData n μ} {i : Fin n} :
    Tendsto
      (fun k =>
        (n : Complex) *
            ((A.radialCoefficient k *
                SeparatedBoundaryLayerCutoffData.coordinateAngularMoment
                  (A.toSeparatedBoundaryLayerCutoffData
                    (n := n) (μ := μ) (D := D) (i := i))) /
              A.normalizer k) -
          (A.radialCoefficient k *
              SeparatedBoundaryLayerCutoffData.totalAngularMoment
                (A.toSeparatedBoundaryLayerCutoffData
                  (n := n) (μ := μ) (D := D) (i := i))) /
            A.normalizer k)
      l (𝓝 0) :=
  (A.toSeparatedBoundaryLayerCutoffData
    (n := n) (μ := μ) (D := D) (i := i)).normalized_cleared_defect_tendsto_zero

/-- The scalar expansion closes the normalized SOR.3 cutoff defect after the
standard angular/contact average is supplied. -/
theorem cleared_defect_div_normalizer_tendsto_zero {n : Nat}
    {μ : Measure (Upstream.ComplexCoordinateSpace n)}
    {D : ComplexSphereContactMomentData n μ} {i : Fin n} :
    Tendsto
      (fun k =>
        ((n : Complex) *
              (A.radialCoefficient k *
                SeparatedBoundaryLayerCutoffData.coordinateAngularMoment
                  (A.toSeparatedBoundaryLayerCutoffData
                    (n := n) (μ := μ) (D := D) (i := i))) -
            A.radialCoefficient k *
              SeparatedBoundaryLayerCutoffData.totalAngularMoment
                (A.toSeparatedBoundaryLayerCutoffData
                  (n := n) (μ := μ) (D := D) (i := i))) /
          A.normalizer k)
      l (𝓝 0) :=
  (A.toSeparatedBoundaryLayerCutoffData
    (n := n) (μ := μ) (D := D) (i := i)).cleared_defect_div_normalizer_tendsto_zero

end BoundaryLayerScalarAsymptoticData

end ScalarObstructionRigidity
end Drk
