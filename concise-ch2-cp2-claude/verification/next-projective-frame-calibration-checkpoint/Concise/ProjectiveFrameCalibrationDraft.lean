import Concise.FrameCompletionExtension

/-!
Projective unit calibration, within the existing complex projective model.
The auxiliary point Y and fourth point S are supplied independently. Their
nonzero join must contain the fixed unit point on the fixed number line;
both auxiliary points are off that line. Representative normalization and a
linear equivalence are derived from these incidence conditions.

The operations remain literal join/meet recipes with every-node Valid retained.
Existing complex division, module structure and the fixed O/X/unit calibration
remain. No field reconstruction, arbitrary uncalibrated frame equivalence,
Hermitian isometry, ball closure or internal geometric certificate is claimed.
-/
noncomputable section
namespace Concise.ProjectiveFrameCalibrationDraft
open Matrix ProjectiveArithmetic ProjectiveArithmetic.Construction

def unitPoint : H := ![1,0,0] + ![0,1,0]

def Calibrated (y s : H) : Prop :=
  ¬ Incident y FrameCompletion.numberLine ∧
  ¬ Incident s FrameCompletion.numberLine ∧
  crossProduct y s ≠ 0 ∧ Incident unitPoint (crossProduct y s)

def heightCoefficient (y s : H) : ℂ := s 2 / y 2

def unitCoefficient (y s : H) : ℂ := s 0 - heightCoefficient y s * y 0

def normalizedAuxiliary (y s : H) : H :=
  (heightCoefficient y s / unitCoefficient y s) • y

theorem transverse_coordinates {y s : H} (h : Calibrated y s) :
    y 2 ≠ 0 ∧ s 2 ≠ 0 :=
  ⟨fun hz => h.1 ((FrameCompletionExtension.numberLine_incident_iff y).2 hz),
   fun hz => h.2.1 ((FrameCompletionExtension.numberLine_incident_iff s).2 hz)⟩

theorem calibration_decomposition {y s : H} (h : Calibrated y s) :
    s = unitCoefficient y s • unitPoint + heightCoefficient y s • y := by
  have hy := (transverse_coordinates h).1
  have hi := h.2.2.2
  norm_num [Incident, unitPoint, cross_apply, dotProduct, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hi
  ext i
  fin_cases i
  · change s 0 = (s 0 - s 2 / y 2 * y 0) * (1 + 0) + (s 2 / y 2) * y 0
    ring
  · change s 1 = (s 0 - s 2 / y 2 * y 0) * (0 + 1) + (s 2 / y 2) * y 1
    field_simp
    linear_combination -hi
  · change s 2 = (s 0 - s 2 / y 2 * y 0) * (0 + 0) + (s 2 / y 2) * y 2
    field_simp
    ring

theorem coefficients_nonzero {y s : H} (h : Calibrated y s) :
    heightCoefficient y s ≠ 0 ∧ unitCoefficient y s ≠ 0 := by
  have ht := transverse_coordinates h
  refine ⟨div_ne_zero ht.2 ht.1, ?_⟩
  intro hz
  have hs := calibration_decomposition h
  rw [hz, zero_smul, zero_add] at hs
  apply h.2.2.1
  rw [hs, LinearMap.map_smul, cross_self, smul_zero]

theorem normalized_transverse {y s : H} (h : Calibrated y s) :
    normalizedAuxiliary y s 2 ≠ 0 := by
  exact mul_ne_zero (div_ne_zero (coefficients_nonzero h).1
    (coefficients_nonzero h).2) (transverse_coordinates h).1

theorem normalize_fourth_point {y s : H} (h : Calibrated y s) :
    (unitCoefficient y s)⁻¹ • s = unitPoint + normalizedAuxiliary y s := by
  calc
    (unitCoefficient y s)⁻¹ • s = (unitCoefficient y s)⁻¹ •
        (unitCoefficient y s • unitPoint + heightCoefficient y s • y) :=
      congrArg (fun v : H => (unitCoefficient y s)⁻¹ • v) (calibration_decomposition h)
    _ = unitPoint + normalizedAuxiliary y s := by
      simp only [smul_add, smul_smul, inv_mul_cancel₀ (coefficients_nonzero h).2,
        one_smul, normalizedAuxiliary, div_eq_inv_mul]

theorem calibrated_iff_of_equivalent {y s y' s' : H}
    (hy : Equivalent y y') (hs : Equivalent s s') :
    Calibrated y s ↔ Calibrated y' s' := by
  have hY := incident_equivalent hy (equivalent_refl FrameCompletion.numberLine)
  have hS := incident_equivalent hs (equivalent_refl FrameCompletion.numberLine)
  have hcross := equivalent_cross hy hs
  have hN := equivalent_nonzero hcross
  have hI := incident_equivalent (equivalent_refl unitPoint) hcross
  unfold Calibrated
  rw [hY, hS, hN, hI]

def projectiveFrame (y s p q : H) : Atom → H
  | .origin => ![1,0,0]
  | .xInfinity => ![0,1,0]
  | .yInfinity => y
  | .calibration => s
  | .left => p
  | .right => q

theorem normalization_atoms {y s : H} (h : Calibrated y s) (p q : H) :
    ∀ a, Equivalent (projectiveFrame y s p q a)
      (FrameCompletionExtension.auxiliaryFrame (normalizedAuxiliary y s) p q a) := by
  intro a
  cases a with
  | origin => exact equivalent_refl _
  | xInfinity => exact equivalent_refl _
  | yInfinity => exact ⟨heightCoefficient y s / unitCoefficient y s,
      div_ne_zero (coefficients_nonzero h).1 (coefficients_nonzero h).2, rfl⟩
  | calibration =>
      exact ⟨(unitCoefficient y s)⁻¹, inv_ne_zero (coefficients_nonzero h).2,
        (normalize_fourth_point h).symm⟩
  | left => exact equivalent_refl _
  | right => exact equivalent_refl _

theorem linear_equivalent (E : H ≃ₗ[ℂ] H) {v w : H} (h : Equivalent v w) :
    Equivalent (E v) (E w) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, hc, E.map_smul c v⟩

/-- The map and all atom equivalences follow from projective unit incidence;
no linear equivalence or normalized vector-sum representative is supplied. -/
theorem calibrated_equivalence_exists {y s y' s' : H}
    (h : Calibrated y s) (h' : Calibrated y' s')
    (p q : H) (hp : Incident p FrameCompletion.numberLine)
    (hq : Incident q FrameCompletion.numberLine) :
    ∃ E : H ≃ₗ[ℂ] H,
      (∀ v, Incident v FrameCompletion.numberLine → E v = v) ∧
      ∀ a, Equivalent (E (projectiveFrame y s p q a)) (projectiveFrame y' s' p q a) := by
  let r := normalizedAuxiliary y s
  let t := normalizedAuxiliary y' s'
  let E := FrameCompletionExtension.extension r t
    (normalized_transverse h) (normalized_transverse h')
  refine ⟨E, FrameCompletionExtension.extension_fixes_numberLine r t
    (normalized_transverse h) (normalized_transverse h'), ?_⟩
  intro a
  have he := linear_equivalent E (normalization_atoms h p q a)
  have ht := FrameCompletionExtension.auxiliaryFrame_transport r t
    (normalized_transverse h) (normalized_transverse h') p q hp hq a
  change E (FrameCompletionExtension.auxiliaryFrame r p q a) =
    FrameCompletionExtension.auxiliaryFrame t p q a at ht
  rw [ht] at he
  exact equivalent_trans he (equivalent_symm (normalization_atoms h' p q a))

theorem construction_independent {y s y' s' : H}
    (h : Calibrated y s) (h' : Calibrated y' s')
    (p q : H) (hp : Incident p FrameCompletion.numberLine)
    (hq : Incident q FrameCompletion.numberLine)
    (e : Construction .point) (hv : Valid (projectiveFrame y s p q) e)
    (hout : Incident (eval (projectiveFrame y s p q) e) FrameCompletion.numberLine) :
    Valid (projectiveFrame y' s' p q) e ∧
      Equivalent (eval (projectiveFrame y s p q) e) (eval (projectiveFrame y' s' p q) e) := by
  obtain ⟨E, hfix, hAtoms⟩ := calibrated_equivalence_exists h h' p q hp hq
  have he := CarriedArithmetic.construction_transport E hAtoms e hv
  exact ⟨he.1, by simpa only [CarriedArithmetic.typedAction, hfix _ hout] using he.2⟩

theorem meet_axis_left (y s p q : H) (l : Construction .line) :
    Incident (eval (projectiveFrame y s p q) (.meet xAxis l)) FrameCompletion.numberLine :=
  meet_incident_left (eval (projectiveFrame y s p q) xAxis) (eval (projectiveFrame y s p q) l)

theorem meet_axis_right (y s p q : H) (l : Construction .line) :
    Incident (eval (projectiveFrame y s p q) (.meet l xAxis)) FrameCompletion.numberLine :=
  meet_incident_right (eval (projectiveFrame y s p q) l) (eval (projectiveFrame y s p q) xAxis)

theorem add_independent {y s y' s' : H}
    (h : Calibrated y s) (h' : Calibrated y' s')
    (p q : H) (hp : Incident p FrameCompletion.numberLine)
    (hq : Incident q FrameCompletion.numberLine)
    (hv : Valid (projectiveFrame y s p q) addConstruction) :
    Valid (projectiveFrame y' s' p q) addConstruction ∧
      Equivalent (eval (projectiveFrame y s p q) addConstruction)
        (eval (projectiveFrame y' s' p q) addConstruction) :=
  construction_independent h h' p q hp hq _ hv (meet_axis_right y s p q _)

theorem neg_independent {y s y' s' : H}
    (h : Calibrated y s) (h' : Calibrated y' s')
    (p q : H) (hp : Incident p FrameCompletion.numberLine)
    (hq : Incident q FrameCompletion.numberLine)
    (hv : Valid (projectiveFrame y s p q) negConstruction) :
    Valid (projectiveFrame y' s' p q) negConstruction ∧
      Equivalent (eval (projectiveFrame y s p q) negConstruction)
        (eval (projectiveFrame y' s' p q) negConstruction) :=
  construction_independent h h' p q hp hq _ hv (meet_axis_left y s p q _)

theorem sub_independent {y s y' s' : H}
    (h : Calibrated y s) (h' : Calibrated y' s')
    (p q : H) (hp : Incident p FrameCompletion.numberLine)
    (hq : Incident q FrameCompletion.numberLine)
    (hv : Valid (projectiveFrame y s p q) subConstruction) :
    Valid (projectiveFrame y' s' p q) subConstruction ∧
      Equivalent (eval (projectiveFrame y s p q) subConstruction)
        (eval (projectiveFrame y' s' p q) subConstruction) :=
  construction_independent h h' p q hp hq _ hv (meet_axis_right y s p q _)

theorem mul_independent {y s y' s' : H}
    (h : Calibrated y s) (h' : Calibrated y' s')
    (p q : H) (hp : Incident p FrameCompletion.numberLine)
    (hq : Incident q FrameCompletion.numberLine)
    (hv : Valid (projectiveFrame y s p q) mulConstruction) :
    Valid (projectiveFrame y' s' p q) mulConstruction ∧
      Equivalent (eval (projectiveFrame y s p q) mulConstruction)
        (eval (projectiveFrame y' s' p q) mulConstruction) :=
  construction_independent h h' p q hp hq _ hv (meet_axis_left y s p q _)

theorem power_returns_to_axis (y s p q : H) (n : Nat) :
    Incident (eval (projectiveFrame y s p q) (PowerCertificateSemantics.powerConstruction n))
      FrameCompletion.numberLine := by
  cases n with
  | zero => exact meet_axis_right y s p q _
  | succ n => exact meet_axis_left y s p q _

theorem power_independent {y s y' s' : H}
    (h : Calibrated y s) (h' : Calibrated y' s')
    (p q : H) (hp : Incident p FrameCompletion.numberLine)
    (hq : Incident q FrameCompletion.numberLine) (n : Nat)
    (hv : Valid (projectiveFrame y s p q) (PowerCertificateSemantics.powerConstruction n)) :
    Valid (projectiveFrame y' s' p q) (PowerCertificateSemantics.powerConstruction n) ∧
      Equivalent (eval (projectiveFrame y s p q) (PowerCertificateSemantics.powerConstruction n))
        (eval (projectiveFrame y' s' p q) (PowerCertificateSemantics.powerConstruction n)) :=
  construction_independent h h' p q hp hq _ hv (power_returns_to_axis y s p q n)

end Concise.ProjectiveFrameCalibrationDraft
