import Drk.Papers.NoFreeParameters.RealGeneratedTransport
import Drk.Papers.NoFreeParameters.QuaternionicCompactIsotropy

/-!
Lift the SAME full real operator kernel from calculated section images.
A label bijection and orthogonal value identifications are finite input
transport data; their literal operator-kernel covariance supplies Gram
preservation. Coverage and fixed-origin range preservation are then derived,
rather than additional hypotheses. The resulting real carrier isometry has
the required evaluated action on every section and every value component.

The quaternionic control calculates this construction for the actual
E_q(c)=c₀+q c₁ evaluator and both unit-quaternion isotropy factors. This is a
degree-one component calculation, not a full reproductive model. No scalar
category, primitive rank, candidate kernel covariance, or actual value action
for an arbitrary H/O realization is inferred from limit uniqueness.
-/

noncomputable section
namespace Drk.FPL.RealOperatorKernelTransport
open scoped InnerProductSpace

variable {X H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

variable (E : X → H →L[ℝ] V) (g : X ≃ X) (A : X → V ≃ₗᵢ[ℝ] V)

/-- Calculated images retain the entire real evaluation value. -/
-- Review role: SUPPORT | RealOperatorKernelTransport.images
def images (a : X × V) : H := (E (g a.1)).adjoint (A a.1 a.2)

/-- The one kernel covariance law is an equality of full value operators,
tested on arbitrary v, with no real-part or scalar-line projection. -/
-- Review role: MAIN | RealOperatorKernelTransport.images_gram
theorem images_gram
    (hK : ∀ x y v, E (g x) ((E (g y)).adjoint (A y v)) =
      A x (E x ((E y).adjoint v))) (a b : X × V) :
    ⟪images E g A a, images E g A b⟫_ℝ =
      ⟪RealGeneratedTransport.adjointSection E a,
        RealGeneratedTransport.adjointSection E b⟫_ℝ := by
  simp only [images, RealGeneratedTransport.adjointSection,
    ContinuousLinearMap.adjoint_inner_left, hK, LinearIsometryEquiv.inner_map_map]

/-- Surjective labels and orthogonal full-value maps supply exact generator
coverage. No density or whole-carrier inverse is separately assumed. -/
-- Review role: BRIDGE | RealOperatorKernelTransport.images_range
theorem images_range : Set.range (images E g A) =
    Set.range (RealGeneratedTransport.adjointSection E) := by
  ext u
  constructor
  · rintro ⟨⟨x,v⟩, rfl⟩
    exact ⟨(g x, A x v), rfl⟩
  · rintro ⟨⟨x,v⟩, rfl⟩
    refine ⟨(g.symm x, (A (g.symm x)).symm v), ?_⟩
    simp [images, RealGeneratedTransport.adjointSection]

variable (hseparate : ∀ u, (∀ x, E x u = 0) → u = 0)
    (hK : ∀ x y v, E (g x) ((E (g y)).adjoint (A y v)) =
      A x (E x ((E y).adjoint v)))

include hseparate in
private theorem images_dense : Dense (Submodule.span ℝ (Set.range (images E g A)) : Set H) := by
  rw [images_range]
  exact CompactKernelParseval.adjoint_sections_dense E hseparate

/-- The real onto carrier map is constructed from those finite sections. -/
-- Review role: SUPPORT | RealOperatorKernelTransport.transport
def transport : H ≃ₗᵢ[ℝ] H :=
  RealGeneratedTransport.transport E hseparate (images E g A)
    (images_gram E g A hK) (images_dense E g A hseparate)

-- Review role: MAIN | RealOperatorKernelTransport.transport_section
theorem transport_section (x : X) (v : V) :
    transport E g A hseparate hK ((E x).adjoint v) =
      (E (g x)).adjoint (A x v) :=
  RealGeneratedTransport.transport_section E hseparate _ _ _ x v

/-- The evaluated law on the entire carrier is a conclusion of the full
kernel calculation, not an assumed pullback of arbitrary content. -/
-- Review role: MAIN | RealOperatorKernelTransport.transport_evaluation
theorem transport_evaluation (x : X) (f : H) :
    E (g x) (transport E g A hseparate hK f) = A x (E x f) := by
  apply ext_inner_left ℝ
  intro v
  obtain ⟨w, rfl⟩ := (A x).surjective v
  rw [← ContinuousLinearMap.adjoint_inner_left, ← transport_section E g A hseparate hK,
    LinearIsometryEquiv.inner_map_map, ContinuousLinearMap.adjoint_inner_left,
    LinearIsometryEquiv.inner_map_map]

/-- All zero fibers are transported, without prescribing a scalar category. -/
-- Review role: BRIDGE | RealOperatorKernelTransport.transport_zero_fiber
theorem transport_zero_fiber (x : X) (f : H) :
    E (g x) (transport E g A hseparate hK f) = 0 ↔ E x f = 0 := by
  rw [transport_evaluation]
  exact (A x).map_eq_zero_iff

private theorem origin_range (o : X) (hfix : g o = o) :
    Set.range (fun v => images E g A (o,v)) = Set.range (E o).adjoint := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨A o v, by simp [images, hfix]⟩
  · rintro ⟨v, rfl⟩
    exact ⟨(A o).symm v, by simp [images, hfix]⟩

/-- Fixed-origin coverage and normalization recover exactly the value map
used in the finite section images. Neither hnull nor a quotient action is
supplied separately. -/
-- Review role: MAIN | RealOperatorKernelTransport.originQuotient_eq
theorem originQuotient_eq (o : X) (hfix : g o = o)
    (hE : (E o).comp (E o).adjoint = 1) :
    RealGeneratedTransport.originQuotient E hseparate (images E g A)
      (images_gram E g A hK) (images_dense E g A hseparate) o hE
      (origin_range E g A o hfix) = A o := by
  ext v
  rw [RealGeneratedTransport.originQuotient_apply]
  simp only [images, hfix]
  have hv := congrArg (fun T : V →L[ℝ] V => T (A o v)) hE
  exact hv

end Drk.FPL.RealOperatorKernelTransport

namespace Drk.FPL.RealOperatorKernelTransport
open Quaternion QuaternionicEvaluationPair QuaternionicCompactIsotropy

/-- Full real value transport by a unit quaternion; no complex slice. -/
-- Review role: SUPPORT | RealOperatorKernelTransport.leftValue
def leftValue (a : ℍ) (ha : normSq a = 1) : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun v := a * v
  invFun v := star a * v
  left_inv v := by
    change star a * (a * v) = v
    rw [← mul_assoc, star_mul_self, ha]
    simp
  right_inv v := by
    change a * (star a * v) = v
    rw [← mul_assoc, self_mul_star, ha]
    simp
  map_add' v w := mul_add a v w
  map_smul' t v := by simp
  norm_map' v := by
    change ‖a * v‖ = ‖v‖
    have hna : ‖a‖ = 1 := by
      rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, ha]
      norm_num
    rw [norm_mul, hna, one_mul]

/-- The genuine two-factor quaternionic label action, including its inverse. -/
-- Review role: SUPPORT | RealOperatorKernelTransport.labelAction
def labelAction (a b : ℍ) (ha : normSq a = 1) (hb : normSq b = 1) : ℍ ≃ ℍ where
  toFun q := a * q * star b
  invFun q := star a * q * b
  left_inv q := by
    have ha' : star a * a = 1 := by rw [star_mul_self, ha]; rfl
    have hb' : star b * b = 1 := by rw [star_mul_self, hb]; rfl
    calc
      _ = (star a * a) * q * (star b * b) := by noncomm_ring
      _ = q := by rw [ha', hb']; simp
  right_inv q := by
    have ha' : a * star a = 1 := by rw [self_mul_star, ha]; rfl
    have hb' : b * star b = 1 := by rw [self_mul_star, hb]; rfl
    calc
      _ = (a * star a) * q * (b * star b) := by noncomm_ring
      _ = q := by rw [ha', hb']; simp

private theorem quaternionic_separates (f : Carrier)
    (h : ∀ q, evaluation q f = 0) : f = 0 := by
  have h0 := h 0
  have h1 := h 1
  change f 0 + 0 * f 1 = 0 at h0
  change f 0 + 1 * f 1 = 0 at h1
  simp only [zero_mul, add_zero] at h0
  simp only [h0, one_mul, zero_add] at h1
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1

private theorem quaternionic_kernel (a b : ℍ) (ha : normSq a = 1) (hb : normSq b = 1)
    (x y v : ℍ) :
    evaluation (labelAction a b ha hb x)
        ((evaluation (labelAction a b ha hb y)).adjoint (leftValue a ha v)) =
      leftValue a ha (evaluation x ((evaluation y).adjoint v)) := by
  rw [evaluation_contraction, evaluation_contraction]
  change (1 + (a*x*star b)*star (a*y*star b)) * (a*v) = a*((1+x*star y)*v)
  have ha' : star a * a = 1 := by rw [star_mul_self, ha]; rfl
  have hb' : star b * b = 1 := by rw [star_mul_self, hb]; rfl
  rw [star_mul, star_mul, star_star]
  calc
    _ = a*v + a*x*(star b*b)*star y*(star a*a)*v := by noncomm_ring
    _ = _ := by rw [ha', hb']; noncomm_ring

/-- The kernel-based construction retains both quaternionic isotropy factors. -/
-- Review role: SUPPORT | RealOperatorKernelTransport.quaternionicLift
def quaternionicLift (a b : ℍ) (ha : normSq a = 1) (hb : normSq b = 1) :
    Carrier ≃ₗᵢ[ℝ] Carrier :=
  transport evaluation (labelAction a b ha hb) (fun _ => leftValue a ha)
    quaternionic_separates (quaternionic_kernel a b ha hb)

/-- The operator generated only from the calculated full kernel and section
images is exactly the actual two-factor coefficient isotropy. -/
-- Review role: MAIN | RealOperatorKernelTransport.quaternionic_transport
theorem quaternionic_transport (a b : ℍ) (ha : normSq a = 1) (hb : normSq b = 1)
    (f : Carrier) : quaternionicLift a b ha hb f = isotropy a b f := by
  let T : Carrier →L[ℝ] Carrier :=
    ⟨isotropy a b, (isotropy a b).continuous_of_finiteDimensional⟩
  have hT : ∀ q v, T ((evaluation q).adjoint v) =
      images evaluation (labelAction a b ha hb) (fun _ => leftValue a ha) (q,v) := by
    intro q v
    rw [evaluation_adjoint]
    simp only [images, evaluation_adjoint]
    apply PiLp.ext
    intro i
    fin_cases i
    · rfl
    · change b*(star q*v) = star (a*q*star b)*(a*v)
      have ha' : star a*a=1 := by rw [star_mul_self, ha]; rfl
      rw [star_mul, star_mul, star_star]
      calc
        _ = b*star q*(star a*a)*v := by rw [ha']; noncomm_ring
        _ = _ := by noncomm_ring
  have heq := RealGeneratedTransport.transport_unique evaluation quaternionic_separates
    (images evaluation (labelAction a b ha hb) (fun _ => leftValue a ha))
    (images_gram evaluation (labelAction a b ha hb) (fun _ => leftValue a ha)
      (quaternionic_kernel a b ha hb))
    (images_dense evaluation (labelAction a b ha hb) (fun _ => leftValue a ha)
      quaternionic_separates) T hT
  exact congrArg (fun L : Carrier →L[ℝ] Carrier => L f) heq

/-- Tangent reversal and its minus sign on the FULL value quotient are now
attached to the same kernel-generated carrier action. -/
-- Review role: BRIDGE | RealOperatorKernelTransport.quaternionic_parity
theorem quaternionic_parity (q : ℍ) (f : Carrier) :
    evaluation (-q) (quaternionicLift (-1) 1 (by simp) (by simp) f) =
      -evaluation q f := by
  rw [quaternionic_transport]
  simpa using QuaternionicCompactIsotropy.evaluation_transport (-1) 1 q (by simp) f

end Drk.FPL.RealOperatorKernelTransport
