-- Review setup: SUPPORT | roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.C7Euler
import Drk.Papers.NoFreeParameters.KernelBoundaryResponse
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free

/-!
Discharge repeated inputs on the existing boundary-return route.

Nontrivial two-term return stability gives generator stability. The canonical
ball kernel gives its horizontal dimension by computation. Neither result
identifies an arbitrary datum's admitted response with that canonical
horizontal subspace, or derives channel containment from exact reproduction.
The channel-equivalence theorem records precisely the strength of that input.
-/

noncomputable section
namespace Drk.FPL.BoundaryConnections

open Drk.DRK KernelBoundaryResponse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Recover the generator from the same nontrivial return. No new response
map or admission domain is chosen. -/
-- Review role: SUPPORT | BoundaryConnections.generator_preserves_of_return_preserves
theorem generator_preserves_of_return_preserves
    (A : Submodule ℂ H) (Q : H →L[ℂ] H) (a b : ℝ) (hb : b ≠ 0)
    (hstable : ∀ x ∈ A, ReturnInvariant.twoTerm Q a b x ∈ A) :
    ∀ x ∈ A, Q x ∈ A := by
  intro x hx
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hv := A.smul_mem (b : ℂ)⁻¹
    (A.sub_mem (hstable x hx) (A.smul_mem (a : ℂ) hx))
  change (b : ℂ)⁻¹ • ((a : ℂ) • x + (b : ℂ) • Q x - (a : ℂ) • x) ∈ A at hv
  simpa only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hbC, one_smul] using hv

/-- Channel containment already supplies admitted-space stability; with
nonzero two-term coefficient, generator stability is therefore redundant. -/
-- Review role: SUPPORT | BoundaryConnections.generator_preserves_of_channel
theorem generator_preserves_of_channel
    (R : Exhaustion.ResponseData H) (Q : H →L[ℂ] H) (a b : ℝ) (hb : b ≠ 0)
    (hchannel : ∀ x ∈ R.admitted, ReturnInvariant.twoTerm Q a b x ∈ R.absorber) :
    ∀ x ∈ R.admitted, Q x ∈ R.admitted :=
  generator_preserves_of_return_preserves R.admitted Q a b hb
    (fun x hx => R.absorber_le (hchannel x hx))

/-- With an absorber already preserved by the generator, channel containment
is equivalent to C7 under exact skew return. The contradiction proof does not
provide an independent supplier of that containment. -/
-- Review role: DIAGNOSTIC | BoundaryConnections.channel_iff_c7
theorem channel_iff_c7 [CompleteSpace H] {X : Type*} [RKHS ℂ H X ℂ]
    (R : Exhaustion.ResponseData H) (Q : H →L[ℂ] H)
    (hQ : Q.adjoint = -Q) (a b : ℝ)
    (hK : KernelTransport.ReturnsKernel (ReturnInvariant.twoTerm Q a b))
    (habsorber : ∀ x ∈ R.absorber, Q x ∈ R.absorber) :
    (∀ x ∈ R.admitted, ReturnInvariant.twoTerm Q a b x ∈ R.absorber) ↔ R.C7 := by
  constructor
  · exact JointResponse.exhaustion_of_twoTerm_kernel_return R Q hQ a b hK
  · intro h x hx
    change R.admitted = R.absorber at h
    rw [h] at hx
    exact JointResponse.twoTerm_preserves R.absorber Q habsorber a b x hx

/-- The canonical kernel's horizontal response is the orthogonal complement
of its nonzero basepoint. This is the current kernel definition. -/
-- Review role: SUPPORT | BoundaryConnections.horizontal_eq_orthogonal
theorem horizontal_eq_orthogonal (z : H) : horizontal z = (ℂ ∙ z)ᗮ := by
  ext v
  rw [mem_horizontal, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- Compute the canonical horizontal count; no dimension-count hypothesis. -/
-- Review role: BRIDGE | BoundaryConnections.horizontal_center_finrank
theorem horizontal_center_finrank {m : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0) :
    Module.finrank ℂ (horizontal (center m ρ)) = m := by
  have hz : center m ρ ≠ 0 := by
    intro h
    have hh := congrArg (fun v : Chart m => v 0) h
    simp [center, hρ] at hh
  haveI : Fact (Module.finrank ℂ (Chart m) = m + 1) := by
    constructor
    simp [Chart]
  rw [horizontal_eq_orthogonal]
  exact Submodule.finrank_orthogonal_span_singleton hz

/-- Within the canonical ball boundary, C7 supplies dimension two with no
independent n-minus-one premise. Actual boundary identification remains explicit
in the use of `horizontal (center m ρ)`. -/
-- Review role: BRIDGE | BoundaryConnections.dimension_two_of_canonical_c7
theorem dimension_two_of_canonical_c7 {m : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0)
    {u : Chart m} (hu : u ≠ 0)
    (hc7 : horizontal (center m ρ) = Submodule.span ℂ {u}) : m + 1 = 2 := by
  have hd := horizontal_center_finrank (m := m) hρ
  rw [hc7, finrank_span_singleton hu] at hd
  omega

/-- The original C7 contradiction and the computed canonical count compose
directly. No finite-channel, count or generator-stability premise is added.
The same transport's actual channel containment is still an input. -/
-- Review role: BRIDGE | BoundaryConnections.dimension_two_of_canonical_return
theorem dimension_two_of_canonical_return {m : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0)
    {X : Type*} [RKHS ℂ (Chart m) X ℂ]
    {u : Chart m} (hu : u ≠ 0) (huH : u ∈ horizontal (center m ρ))
    (Q : Chart m →L[ℂ] Chart m) (hQ : Q.adjoint = -Q) (a b : ℝ)
    (hK : KernelTransport.ReturnsKernel (ReturnInvariant.twoTerm Q a b))
    (hchannel : ∀ v ∈ horizontal (center m ρ),
      ReturnInvariant.twoTerm Q a b v ∈ Submodule.span ℂ {u}) : m + 1 = 2 := by
  let R : Exhaustion.ResponseData (Chart m) :=
    ⟨horizontal (center m ρ), Submodule.span ℂ {u},
      (Submodule.span_singleton_le_iff_mem u _).mpr huH⟩
  exact dimension_two_of_canonical_c7 hρ hu
    (JointResponse.exhaustion_of_twoTerm_kernel_return R Q hQ a b hK hchannel)

section GeneratedScalars

variable [CompleteSpace H]

local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance : IsScalarTower ℝ ℂ H where
  smul_assoc r c v := by
    change ((r : ℂ) * c) • v = (r : ℂ) • (c • v)
    exact mul_smul (r : ℂ) c v
local instance : IsScalarTower ℝ (H →L[ℂ] H) H where
  smul_assoc _ _ _ := rfl

/-- The generated complex action and the geometric complex action need not
be equal. They extend the same real action on the same boundary, so their
complex dimensions agree by the real/complex tower law. -/
-- Review role: BRIDGE | BoundaryConnections.generated_boundary_finrank
theorem generated_boundary_finrank {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b) (V : Submodule ℂ H)
    (hstable : ∀ v ∈ V, Q v ∈ V) :
    letI := C7Euler.returnComplexAction h
    Module.finrank ℂ (C7Euler.boundaryOfReturn h V hstable) = Module.finrank ℂ V := by
  have hold := Module.finrank_mul_finrank ℝ ℂ V
  have hext (r : ℝ) (v : H) :
      letI := C7Euler.returnComplexAction h; (r : ℂ) • v = r • v :=
    C7Euler.complexAction_extends_real Q (C7Euler.returnFrequency_pos h)
      (C7Euler.returnFrequency_square h) r v
  letI := C7Euler.returnComplexAction h
  letI : IsScalarTower ℝ ℂ H := IsScalarTower.of_algebraMap_smul hext
  let B := C7Euler.boundaryOfReturn h V hstable
  let e : B ≃ₗ[ℝ] V := {
    toFun := fun v => ⟨v.val, v.property⟩
    invFun := fun v => ⟨v.val, v.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hnew := Module.finrank_mul_finrank ℝ ℂ B
  have he := e.finrank_eq
  rw [Complex.finrank_real_complex] at hold hnew
  dsimp [B] at hnew he
  omega

/-- Connect the computed canonical count directly to C7Euler's generated
boundary. No scalar-action identification or repeated count is supplied. -/
-- Review role: BRIDGE | BoundaryConnections.generated_boundary_center_finrank
theorem generated_boundary_center_finrank {m : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0)
    {Q : Chart m →L[ℂ] Chart m} {u : Chart m} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b)
    (hstable : ∀ v ∈ horizontal (center m ρ), Q v ∈ horizontal (center m ρ)) :
    letI := C7Euler.returnComplexAction h
    Module.finrank ℂ
      (C7Euler.boundaryOfReturn h (horizontal (center m ρ)) hstable) = m :=
  (generated_boundary_finrank h _ hstable).trans (horizontal_center_finrank hρ)

/-- The generated-response C7 route now consumes the canonical count as a
theorem. C7 still concerns this specific boundary and generated absorber;
it is not silently replaced by C7 for an arbitrary evaluated image. -/
-- Review role: BRIDGE | BoundaryConnections.dimension_two_of_generated_canonical_c7
theorem dimension_two_of_generated_canonical_c7 {m : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0)
    {Q : Chart m →L[ℂ] Chart m} {u : Chart m} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b)
    (hstable : ∀ v ∈ horizontal (center m ρ), Q v ∈ horizontal (center m ρ))
    (hu : u ∈ horizontal (center m ρ))
    (hc7 : letI := C7Euler.returnComplexAction h
      (C7Euler.boundaryResponseOfReturn h (horizontal (center m ρ)) hstable hu).C7) :
    m + 1 = 2 :=
  (C7Euler.boundary_selection_of_return_c7 h _ hstable hu hc7 (n := m + 1)
    (by simpa using generated_boundary_center_finrank hρ h hstable)).2.2.2.2

end GeneratedScalars

end Drk.FPL.BoundaryConnections
