import Drk.Papers.NoFreeParameters.QuaternionicProducedPhaseConnection

/-!
A stronger obstruction to preserving the same scalar phase plane: even a
REAL-linear action of unit quaternions on one complex line cannot restrict
to the weight-one circle. The quaternionic j must anticommute with i and
square to -1. On a complex line, anticommutation forces J(z)=J(1)*conj(z),
whose square has nonnegative real coefficient, contradicting J^2=-1.

No character, complex linearity of j, continuity, or metric is assumed.
The representation on the same real two-plane and its actual circle weight
remain explicit obligations. This does not supply preservation of a line
by a generic reproductive construction or exclude all quaternionic candidates.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicSemilinearObstruction

open QuaternionicPhaseCharacter QuaternionicGeneratorContraction

/-- A real-linear map anticommuting with the usual complex structure is
necessarily conjugate-linear on this one-dimensional complex carrier. -/
-- Review role: MAIN | QuaternionicSemilinearObstruction.antilinear_formula
theorem antilinear_formula (J : ℂ →ₗ[ℝ] ℂ)
    (hanti : ∀ z, J (Complex.I * z) = -Complex.I * J z) (z : ℂ) :
    J z = J 1 * star z := by
  have hI : J Complex.I = -Complex.I * J 1 := by simpa using hanti 1
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    simp [Complex.real_smul]
  calc
    J z = z.re • J 1 + z.im • J Complex.I := by
      conv_lhs => rw [hz]
      rw [map_add, map_smul, map_smul]
    _ = J 1 * star z := by
      rw [hI]
      apply Complex.ext <;> simp [Complex.real_smul, Complex.mul_re, Complex.mul_im] <;> ring

/-- The real coefficient of the square is a sum of two squares. -/
-- Review role: BRIDGE | QuaternionicSemilinearObstruction.antilinear_square_re
theorem antilinear_square_re (J : ℂ →ₗ[ℝ] ℂ)
    (hanti : ∀ z, J (Complex.I * z) = -Complex.I * J z) :
    (J (J 1)).re = (J 1).re ^ 2 + (J 1).im ^ 2 := by
  rw [antilinear_formula J hanti (J 1)]
  simp [Complex.mul_re, pow_two]

/-- Allowing conjugation of scalars does not permit a quaternionic j action
on the same real phase plane: its required square is negative. -/
-- Review role: MAIN | QuaternionicSemilinearObstruction.no_antilinear_negative_square
theorem no_antilinear_negative_square (J : ℂ →ₗ[ℝ] ℂ)
    (hanti : ∀ z, J (Complex.I * z) = -Complex.I * J z)
    (hsquare : ∀ z, J (J z) = -z) : False := by
  have h := congrArg Complex.re (hsquare 1)
  rw [antilinear_square_re J hanti] at h
  norm_num at h
  nlinarith [sq_nonneg (J 1).re, sq_nonneg (J 1).im]

/-- Both quaternionic quarter phases square to the same central element. -/
-- Review role: SUPPORT | QuaternionicSemilinearObstruction.j_square_eq_i_square
theorem j_square_eq_i_square : jPhase * jPhase = iPhase * iPhase := by
  apply Subtype.ext
  change jUnit * jUnit = iUnit * iUnit
  apply Quaternion.ext <;> norm_num [jUnit, iUnit]

/-- The phase-reversing quaternion relation, before taking any readout. -/
-- Review role: SUPPORT | QuaternionicSemilinearObstruction.j_mul_i
theorem j_mul_i : jPhase * iPhase = iPhase⁻¹ * jPhase := by
  calc
    jPhase * iPhase = (jPhase * iPhase * jPhase⁻¹) * jPhase := by group
    _ = iPhase⁻¹ * jPhase := by rw [j_conjugates_i_to_inverse]

/-- No real-linear representation on the same complex scalar plane can
extend its actual weight-one quarter phase, even with conjugate-linear j. -/
-- Review role: MAIN | QuaternionicSemilinearObstruction.no_real_representation_weight_one
theorem no_real_representation_weight_one
    (ρ : PhaseGroup →* Module.End ℝ ℂ)
    (hweight : ∀ z, ρ iPhase z = Complex.I * z) : False := by
  have hinv (z : ℂ) : ρ iPhase⁻¹ z = -Complex.I * z := by
    have hz : ρ iPhase (-Complex.I * z) = z := by
      rw [hweight]
      ring_nf
      simp
    calc
      ρ iPhase⁻¹ z = ρ iPhase⁻¹ (ρ iPhase (-Complex.I * z)) := by rw [hz]
      _ = -Complex.I * z := by
        change (ρ iPhase⁻¹ * ρ iPhase) (-Complex.I * z) = _
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
  apply no_antilinear_negative_square (ρ jPhase)
  · intro z
    calc
      ρ jPhase (Complex.I * z) = ρ jPhase (ρ iPhase z) := by rw [hweight]
      _ = ρ (jPhase * iPhase) z := by rw [map_mul]; rfl
      _ = ρ (iPhase⁻¹ * jPhase) z := by rw [j_mul_i]
      _ = ρ iPhase⁻¹ (ρ jPhase z) := by rw [map_mul]; rfl
      _ = -Complex.I * ρ jPhase z := hinv _
  · intro z
    calc
      ρ jPhase (ρ jPhase z) = ρ (jPhase * jPhase) z := by rw [map_mul]; rfl
      _ = ρ (iPhase * iPhase) z := by rw [j_square_eq_i_square]
      _ = ρ iPhase (ρ iPhase z) := by rw [map_mul]; rfl
      _ = -z := by rw [hweight, hweight, ← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-- A nonzero actual phase and its quarter rotation form a real basis.
Their calculated images determine the entire real-linear scalar action. -/
-- Review role: BRIDGE | QuaternionicSemilinearObstruction.rotation_from_one_phase
theorem rotation_from_one_phase (T : ℂ →ₗ[ℝ] ℂ) {d : ℂ} (hd : d ≠ 0)
    (hfirst : T d = Complex.I * d) (hsecond : T (Complex.I * d) = -d)
    (z : ℂ) : T z = Complex.I * z := by
  have hz : z = (z / d).re • d + (z / d).im • (Complex.I * d) := by
    calc
      z = (z / d) * d := (div_mul_cancel₀ z hd).symm
      _ = ((z / d).re + (z / d).im * Complex.I) * d := by rw [Complex.re_add_im]
      _ = _ := by simp only [Complex.real_smul]; ring
  calc
    T z = (z / d).re • T d + (z / d).im • T (Complex.I * d) := by
      conv_lhs => rw [hz]
      rw [map_add, map_smul, map_smul]
    _ = Complex.I * ((z / d).re • d + (z / d).im • (Complex.I * d)) := by
      rw [hfirst, hsecond]
      apply Complex.ext <;> simp [Complex.real_smul, Complex.mul_re, Complex.mul_im]
      ring
    _ = Complex.I * z := by rw [← hz]

/-- Agreement with the actual circle orbit at one nonzero decoded value
already determines the forbidden real two-dimensional representation. -/
-- Review role: MAIN | QuaternionicSemilinearObstruction.no_real_representation_on_phase_orbit
theorem no_real_representation_on_phase_orbit
    (ρ : PhaseGroup →* Module.End ℝ ℂ) {d : ℂ} (hd : d ≠ 0)
    (hcircle : ∀ ζ : unitary ℂ,
      ρ (QuaternionicPhaseEmbedding.circleEmbedding ζ) d = (ζ : ℂ) * d) : False := by
  have hfirst : ρ iPhase d = Complex.I * d := by
    simpa only [QuaternionicPhaseEmbedding.circleEmbedding_i,
      QuaternionicPhaseEmbedding.iCircle_coe] using hcircle QuaternionicPhaseEmbedding.iCircle
  have hsecond : ρ iPhase (Complex.I * d) = -d := by
    have h := hcircle (QuaternionicPhaseEmbedding.iCircle * QuaternionicPhaseEmbedding.iCircle)
    rw [map_mul, QuaternionicPhaseEmbedding.circleEmbedding_i, map_mul] at h
    change ρ iPhase (ρ iPhase d) = ((Complex.I * Complex.I) * d) at h
    simpa only [hfirst, Complex.I_mul_I, neg_one_mul] using h
  exact no_real_representation_weight_one ρ
    (rotation_from_one_phase (ρ iPhase) hd hfirst hsecond)

open GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualSuccessorCovariance
open ProducedPhaseCharacter QuaternionicPhaseEmbedding QuaternionicProducedPhaseConnection

/-- Even real-linear transport of the same produced scalar plane is
incompatible with full quaternionic transport. The actual source weight is
calculated from the decoder; no character or complex-linearity is supplied.
The same-readout and full-input orbit identifications remain explicit. -/
-- Review role: MAIN | QuaternionicSemilinearObstruction.no_real_transport_for_actual_decoder
theorem no_real_transport_for_actual_decoder
    {compact : Bool} {Index S : Type*} [MulAction PhaseGroup S]
    (decode : S → ℂ) (embed : State compact Index → S)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (hread : ∀ t, GluedAdmitted compact Index t → decode (embed t) = decodedPhase t)
    (hinput : ∀ ζ : unitary ℂ,
      circleEmbedding ζ • embed s =
        embed (transportState compact Index (ActualPhaseCharacter.axisEmbedding ζ) s))
    (ρ : PhaseGroup →* Module.End ℝ ℂ)
    (htransport : ∀ g, decode (g • embed s) = ρ g (decode (embed s))) : False := by
  apply no_real_representation_on_phase_orbit ρ (d := decodedPhase s) (decodedPhase_nonzero hs)
  intro ζ
  calc
    ρ (circleEmbedding ζ) (decodedPhase s) = decode (circleEmbedding ζ • embed s) := by
      rw [htransport, hread s hs]
    _ = decodedPhase (transportState compact Index (ActualPhaseCharacter.axisEmbedding ζ) s) := by
      rw [hinput, hread _ (transportState_admitted compact Index _
        (ActualPhaseCharacter.axisEmbedding ζ).property.1 hs)]
    _ = (ζ : ℂ) * decodedPhase s := decoded_axis_weight ζ hs

end Drk.FPL.QuaternionicSemilinearObstruction
