import Concise.FrameCompletion

/-!
An explicit extension between vector-calibrated auxiliary completions of the
existing number line. For transverse r,t, the linear map
v ↦ v + (v₂/r₂) • (t-r) fixes the whole number-line vector subspace and sends
r to t. Its inverse is the same formula with r,t interchanged.

This uses the existing complex field/module and scalar division to construct
a coordinate change. Arithmetic outputs remain the literal incidence recipes.
The fourth frame point is explicitly O+X+r or O+X+t. No arbitrary projective
calibration, Hermitian-isometry, ball-closure or scalar-foundation elimination
claim is made. Original recursive node-validity conditions remain explicit.
-/
noncomputable section
namespace Concise.FrameCompletionExtensionDraft
open Matrix ProjectiveArithmetic ProjectiveArithmetic.Construction

def replace (r t v : H) : H := v + (v 2 / r 2) • (t-r)

def replaceLinear (r t : H) : H →ₗ[ℂ] H where
  toFun := replace r t
  map_add' v w := by
    ext i
    simp only [replace, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      add_div, add_mul]
    ring
  map_smul' a v := by
    ext i
    simp only [replace, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

theorem replace_height (r t v : H) (hr : r 2 ≠ 0) :
    replace r t v 2 = v 2 * t 2 / r 2 := by
  simp only [replace, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem replace_inverse (r t v : H) (hr : r 2 ≠ 0) (ht : t 2 ≠ 0) :
    replace t r (replace r t v) = v := by
  ext i
  simp only [replace, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

def extension (r t : H) (hr : r 2 ≠ 0) (ht : t 2 ≠ 0) : H ≃ₗ[ℂ] H :=
  { replaceLinear r t with
    invFun := replace t r
    left_inv v := replace_inverse r t v hr ht
    right_inv v := replace_inverse t r v ht hr }

theorem extension_apply (r t : H) (hr : r 2 ≠ 0) (ht : t 2 ≠ 0) (v : H) :
    extension r t hr ht v = v + (v 2 / r 2) • (t-r) := rfl

theorem numberLine_incident_iff (v : H) :
    Incident v FrameCompletion.numberLine ↔ v 2 = 0 := by
  simp [FrameCompletion.numberLine, xAxis, O, X, eval, frame, Incident,
    cross_apply, dotProduct, Fin.sum_univ_succ, Matrix.cons_val_two]

theorem extension_fixes_numberLine (r t : H) (hr : r 2 ≠ 0) (ht : t 2 ≠ 0)
    (v : H) (hv : Incident v FrameCompletion.numberLine) :
    extension r t hr ht v = v := by
  rw [extension_apply, (numberLine_incident_iff v).1 hv]
  simp

theorem extension_sends_auxiliary (r t : H) (hr : r 2 ≠ 0) (ht : t 2 ≠ 0) :
    extension r t hr ht r = t := by
  rw [extension_apply, div_self hr, one_smul]
  abel

theorem extension_exists (r t : H)
    (hr : ¬ Incident r FrameCompletion.numberLine)
    (ht : ¬ Incident t FrameCompletion.numberLine) :
    ∃ E : H ≃ₗ[ℂ] H,
      (∀ v, Incident v FrameCompletion.numberLine → E v = v) ∧ E r = t := by
  have hr' : r 2 ≠ 0 := fun h => hr ((numberLine_incident_iff r).2 h)
  have ht' : t 2 ≠ 0 := fun h => ht ((numberLine_incident_iff t).2 h)
  exact ⟨extension r t hr' ht', extension_fixes_numberLine r t hr' ht',
    extension_sends_auxiliary r t hr' ht'⟩

/-- Literal vector-calibrated completion; the fourth point is a specified
module sum. The original input vectors are retained. -/
def auxiliaryFrame (r p q : H) : Atom → H
  | .origin => ![1, 0, 0]
  | .xInfinity => ![0, 1, 0]
  | .yInfinity => r
  | .calibration => ![1, 0, 0] + ![0, 1, 0] + r
  | .left => p
  | .right => q

/-- This family contains the original literal calibration, not just an
unrelated frame with the same numerical readout. -/
theorem auxiliaryFrame_standard (p q : H) :
    auxiliaryFrame ![0, 0, 1] p q = frame p q := by
  funext a
  cases a <;> simp only [auxiliaryFrame, frame]
  ext i
  fin_cases i <;> norm_num

theorem auxiliaryFrame_general_position (r p q : H) (hr : r 2 ≠ 0) :
    ¬ Incident (auxiliaryFrame r p q .origin)
      (crossProduct (auxiliaryFrame r p q .xInfinity) (auxiliaryFrame r p q .yInfinity)) ∧
    ¬ Incident (auxiliaryFrame r p q .origin)
      (crossProduct (auxiliaryFrame r p q .xInfinity) (auxiliaryFrame r p q .calibration)) ∧
    ¬ Incident (auxiliaryFrame r p q .origin)
      (crossProduct (auxiliaryFrame r p q .yInfinity) (auxiliaryFrame r p q .calibration)) ∧
    ¬ Incident (auxiliaryFrame r p q .xInfinity)
      (crossProduct (auxiliaryFrame r p q .yInfinity) (auxiliaryFrame r p q .calibration)) := by
  norm_num [Incident, auxiliaryFrame, cross_apply, dotProduct, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  ring_nf
  simpa only [neg_ne_zero, and_self] using hr

theorem auxiliaryFrame_transport (r t : H) (hr : r 2 ≠ 0) (ht : t 2 ≠ 0)
    (p q : H) (hp : Incident p FrameCompletion.numberLine)
    (hq : Incident q FrameCompletion.numberLine) :
    ∀ a, extension r t hr ht (auxiliaryFrame r p q a) = auxiliaryFrame t p q a := by
  have hO := extension_fixes_numberLine r t hr ht ![1, 0, 0]
    ((numberLine_incident_iff _).2 rfl)
  have hX := extension_fixes_numberLine r t hr ht ![0, 1, 0]
    ((numberLine_incident_iff _).2 rfl)
  intro a
  cases a with
  | origin => exact hO
  | xInfinity => exact hX
  | yInfinity => exact extension_sends_auxiliary r t hr ht
  | calibration =>
      simp only [auxiliaryFrame, map_add, hO, hX, extension_sends_auxiliary]
  | left => exact extension_fixes_numberLine r t hr ht p hp
  | right => exact extension_fixes_numberLine r t hr ht q hq

/-- The required map now exists for these two precisely specified transverse
completions; it is no longer an additional supplied E premise. -/
theorem auxiliary_equivalence_exists (r t : H) (hr : r 2 ≠ 0) (ht : t 2 ≠ 0)
    (p q : H) (hp : Incident p FrameCompletion.numberLine)
    (hq : Incident q FrameCompletion.numberLine) :
    ∃ E : H ≃ₗ[ℂ] H,
      (∀ v, Incident v FrameCompletion.numberLine → E v = v) ∧
      ∀ a, E (auxiliaryFrame r p q a) = auxiliaryFrame t p q a :=
  ⟨extension r t hr ht, extension_fixes_numberLine r t hr ht,
    auxiliaryFrame_transport r t hr ht p q hp hq⟩

theorem auxiliary_construction_independent (r t : H) (hr : r 2 ≠ 0) (ht : t 2 ≠ 0)
    (p q : H) (hp : Incident p FrameCompletion.numberLine)
    (hq : Incident q FrameCompletion.numberLine)
    (e : Construction .point) (hv : Valid (auxiliaryFrame r p q) e)
    (hout : Incident (eval (auxiliaryFrame r p q) e) FrameCompletion.numberLine) :
    Valid (auxiliaryFrame t p q) e ∧
      Equivalent (eval (auxiliaryFrame r p q) e) (eval (auxiliaryFrame t p q) e) := by
  have ha : ∀ a, Equivalent (extension r t hr ht (auxiliaryFrame r p q a))
      (auxiliaryFrame t p q a) := by
    intro a
    rw [auxiliaryFrame_transport r t hr ht p q hp hq]
    exact equivalent_refl _
  have h := CarriedArithmetic.construction_transport (extension r t hr ht) ha e hv
  exact ⟨h.1, by simpa only [CarriedArithmetic.typedAction,
    extension_fixes_numberLine r t hr ht _ hout] using h.2⟩

theorem auxiliary_meet_axis_left (r p q : H) (l : Construction .line) :
    Incident (eval (auxiliaryFrame r p q) (.meet xAxis l)) FrameCompletion.numberLine :=
  meet_incident_left (eval (auxiliaryFrame r p q) xAxis) (eval (auxiliaryFrame r p q) l)

theorem auxiliary_meet_axis_right (r p q : H) (l : Construction .line) :
    Incident (eval (auxiliaryFrame r p q) (.meet l xAxis)) FrameCompletion.numberLine :=
  meet_incident_right (eval (auxiliaryFrame r p q) l) (eval (auxiliaryFrame r p q) xAxis)

theorem add_auxiliary_independent (r t : H) (hr : r 2 ≠ 0) (ht : t 2 ≠ 0)
    (p q : H) (hp : Incident p FrameCompletion.numberLine)
    (hq : Incident q FrameCompletion.numberLine)
    (hv : Valid (auxiliaryFrame r p q) addConstruction) :
    Valid (auxiliaryFrame t p q) addConstruction ∧
      Equivalent (eval (auxiliaryFrame r p q) addConstruction)
        (eval (auxiliaryFrame t p q) addConstruction) :=
  auxiliary_construction_independent r t hr ht p q hp hq _ hv
    (auxiliary_meet_axis_right r p q _)

theorem neg_auxiliary_independent (r t : H) (hr : r 2 ≠ 0) (ht : t 2 ≠ 0)
    (p q : H) (hp : Incident p FrameCompletion.numberLine)
    (hq : Incident q FrameCompletion.numberLine)
    (hv : Valid (auxiliaryFrame r p q) negConstruction) :
    Valid (auxiliaryFrame t p q) negConstruction ∧
      Equivalent (eval (auxiliaryFrame r p q) negConstruction)
        (eval (auxiliaryFrame t p q) negConstruction) :=
  auxiliary_construction_independent r t hr ht p q hp hq _ hv
    (auxiliary_meet_axis_left r p q _)

theorem sub_auxiliary_independent (r t : H) (hr : r 2 ≠ 0) (ht : t 2 ≠ 0)
    (p q : H) (hp : Incident p FrameCompletion.numberLine)
    (hq : Incident q FrameCompletion.numberLine)
    (hv : Valid (auxiliaryFrame r p q) subConstruction) :
    Valid (auxiliaryFrame t p q) subConstruction ∧
      Equivalent (eval (auxiliaryFrame r p q) subConstruction)
        (eval (auxiliaryFrame t p q) subConstruction) :=
  auxiliary_construction_independent r t hr ht p q hp hq _ hv
    (auxiliary_meet_axis_right r p q _)

theorem mul_auxiliary_independent (r t : H) (hr : r 2 ≠ 0) (ht : t 2 ≠ 0)
    (p q : H) (hp : Incident p FrameCompletion.numberLine)
    (hq : Incident q FrameCompletion.numberLine)
    (hv : Valid (auxiliaryFrame r p q) mulConstruction) :
    Valid (auxiliaryFrame t p q) mulConstruction ∧
      Equivalent (eval (auxiliaryFrame r p q) mulConstruction)
        (eval (auxiliaryFrame t p q) mulConstruction) :=
  auxiliary_construction_independent r t hr ht p q hp hq _ hv
    (auxiliary_meet_axis_left r p q _)

theorem auxiliary_power_returns_to_axis (r p q : H) (n : Nat) :
    Incident (eval (auxiliaryFrame r p q) (PowerCertificateSemantics.powerConstruction n))
      FrameCompletion.numberLine := by
  cases n with
  | zero => exact auxiliary_meet_axis_right r p q _
  | succ n => exact auxiliary_meet_axis_left r p q _

theorem power_auxiliary_independent (r t : H) (hr : r 2 ≠ 0) (ht : t 2 ≠ 0)
    (p q : H) (hp : Incident p FrameCompletion.numberLine)
    (hq : Incident q FrameCompletion.numberLine) (n : Nat)
    (hv : Valid (auxiliaryFrame r p q) (PowerCertificateSemantics.powerConstruction n)) :
    Valid (auxiliaryFrame t p q) (PowerCertificateSemantics.powerConstruction n) ∧
      Equivalent (eval (auxiliaryFrame r p q) (PowerCertificateSemantics.powerConstruction n))
        (eval (auxiliaryFrame t p q) (PowerCertificateSemantics.powerConstruction n)) :=
  auxiliary_construction_independent r t hr ht p q hp hq _ hv
    (auxiliary_power_returns_to_axis r p q n)

end Concise.FrameCompletionExtensionDraft
