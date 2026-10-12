import Drk.Papers.NoFreeParameters.TwoEvaluationFiberMetric
import Drk.Papers.NoFreeParameters.CanonicalKernelPairMetric
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL.TwoEvaluationFiberMetric
open scoped InnerProductSpace

private abbrev E := EuclideanSpace ℂ (Fin 2)

private instance : RKHS ℂ E E ℂ where
  coeCLM := ContinuousLinearMap.pi (fun x : E => innerSL ℂ x)
  coeCLM_injective := by
    intro f g h
    apply ext_inner_left ℂ
    intro x
    exact congrFun h x

private theorem section_eq (x : E) : RKHS.kerFun E x 1 = x := by
  apply ext_inner_right ℂ
  intro f
  rw [RKHS.kerFun_inner]
  simp only [RCLike.inner_apply, map_one, mul_one]
  rfl

private theorem kernel (x y : E) : RKHS.kernel E x y 1 = inner ℂ x y := by
  rw [← RKHS.kerFun_apply, section_eq]
  rfl

private def a : E := EuclideanSpace.single 0 1
private def b : E := EuclideanSpace.single 1 1

private theorem norm_ab : ‖a + b‖ ^ 2 = 2 := by
  rw [pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) a b
    (by simp [a, b, EuclideanSpace.inner_single_left])]
  norm_num [a, b]

-- Orthogonal evaluation planes have zero normalized overlap.
example : overlap (H := E) a b = 0 := by
  rw [overlap_eq_kernel]
  simp [kernel, a, b, PiLp.inner_apply]

-- A nonorthogonal pair is detected without a normalized origin or any
-- assumed law for scalar phases of transported sections.
example : overlap (H := E) a (a + b) = 1 / 2 := by
  rw [overlap_eq_kernel]
  have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
      EuclideanSpace.single (1 : Fin 2) 1‖ ^ 2 = 2 := norm_ab
  norm_num [kernel, inner_add_left, inner_add_right, a, b,
    PiLp.inner_apply, Fin.sum_univ_succ, ← Complex.ofReal_pow, hnorm]

-- No real isometry can simultaneously preserve the first zero fiber and
-- carry the orthogonal second one to the nonorthogonal third one.
example : ¬ ∃ U : E ≃ₗᵢ[ℝ] E,
    (∀ f : E, (RKHS.coeCLM ℂ f) a = 0 ↔ (RKHS.coeCLM ℂ (U f)) a = 0) ∧
    (∀ f : E, (RKHS.coeCLM ℂ f) b = 0 ↔ (RKHS.coeCLM ℂ (U f)) (a + b) = 0) := by
  rintro ⟨U, ha, hb⟩
  have h := overlap_of_two_fibers U a b a (a + b)
    (by rw [section_eq]; simp [a]) (by rw [section_eq]; simp [b])
    (by rw [section_eq]; simp [a])
    (by
      rw [section_eq]
      intro h
      have h0 := congrArg (fun v : E => v 0) h
      norm_num [a, b] at h0) ha hb
  rw [overlap_eq_kernel, overlap_eq_kernel] at h
  have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
      EuclideanSpace.single (1 : Fin 2) 1‖ ^ 2 = 2 := norm_ab
  norm_num [kernel, inner_add_left, inner_add_right, a, b,
    PiLp.inner_apply, Fin.sum_univ_succ, ← Complex.ofReal_pow, hnorm] at h

-- The identical nullspace pair is allowed under a global real sign; exact
-- section fixedness is deliberately not an obligation of the metric test.
example : overlap (H := E) a b = overlap (H := E) a b := by
  apply overlap_of_two_fibers (LinearIsometryEquiv.neg ℝ) a b a b <;>
    first | (rw [section_eq]; simp [a, b]) | (intro f; simp)

section CandidateProbes
open Drk.FPL CanonicalKernelPairMetric

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

-- Any positive quaternionic dimension is covered by one chosen coordinate.
-- Only these TWO source evaluation fibers and TWO actual normalized overlap
-- readings are identified; no full-kernel restriction or scalar phase law
-- is inferred. Both transports belong to the SAME real isometry U.
example {m : ℕ} (a : Fin m)
    [RKHS ℂ H (QuaternionicBoundaryObstruction.Horizontal m) ℂ]
    (compact : Bool) (p : ℕ) (hp : p ≠ 0) (U : H ≃ₗᵢ[ℝ] H)
    (hi : RKHS.kerFun H (QuaternionicInverterSquare.slice a inputProbe) 1 ≠ 0)
    (hr : RKHS.kerFun H (QuaternionicInverterSquare.slice a realProbe) 1 ≠ 0)
    (ht : RKHS.kerFun H (QuaternionicInverterSquare.slice a rootProbe) 1 ≠ 0)
    (hinput : ∀ f : H,
      f (QuaternionicInverterSquare.slice a inputProbe) = 0 ↔
        (U f) (QuaternionicInverterSquare.inverterRoot m
          (QuaternionicInverterSquare.slice a inputProbe)) = 0)
    (hreal : ∀ f : H,
      f (QuaternionicInverterSquare.slice a realProbe) = 0 ↔
        (U f) (QuaternionicInverterSquare.inverterRoot m
          (QuaternionicInverterSquare.slice a realProbe)) = 0)
    (hsource : overlap (H := H) (QuaternionicInverterSquare.slice a inputProbe)
        (QuaternionicInverterSquare.slice a realProbe) =
      kernelAngle (KernelJetCarrier.kernel compact p) inputProbe realProbe)
    (htarget : overlap (H := H) (QuaternionicInverterSquare.slice a rootProbe)
        (QuaternionicInverterSquare.slice a realProbe) =
      kernelAngle (KernelJetCarrier.kernel compact p) rootProbe realProbe) : False := by
  obtain ⟨hmove, hfix⟩ := quaternionic_probe_transport a
  have h := overlap_of_two_fibers U
    (QuaternionicInverterSquare.slice a inputProbe)
    (QuaternionicInverterSquare.slice a realProbe)
    (QuaternionicInverterSquare.slice a rootProbe)
    (QuaternionicInverterSquare.slice a realProbe) hi hr ht hr
    (by simpa only [hmove] using hinput)
    (by simpa only [hfix] using hreal)
  exact pair_ne compact p hp (hsource.symm.trans (h.trans htarget))

-- The octonionic root is the genuine Fano product automorphism, not an
-- associative group action postulated on unit octonions. The same two-fiber
-- metric test applies at every positive canonical degree and either sign.
example [RKHS ℂ H OctonionicBoundaryObstruction.Horizontal ℂ]
    (compact : Bool) (p : ℕ) (hp : p ≠ 0) (U : H ≃ₗᵢ[ℝ] H)
    (hi : RKHS.kerFun H (OctonionicCompactPhaseAudit.slice inputProbe) 1 ≠ 0)
    (hr : RKHS.kerFun H (OctonionicCompactPhaseAudit.slice realProbe) 1 ≠ 0)
    (ht : RKHS.kerFun H (OctonionicCompactPhaseAudit.slice rootProbe) 1 ≠ 0)
    (hinput : ∀ f : H,
      f (OctonionicCompactPhaseAudit.slice inputProbe) = 0 ↔
        (U f) (OctonionicInverterSquare.inverterRoot
          (OctonionicCompactPhaseAudit.slice inputProbe)) = 0)
    (hreal : ∀ f : H,
      f (OctonionicCompactPhaseAudit.slice realProbe) = 0 ↔
        (U f) (OctonionicInverterSquare.inverterRoot
          (OctonionicCompactPhaseAudit.slice realProbe)) = 0)
    (hsource : overlap (H := H) (OctonionicCompactPhaseAudit.slice inputProbe)
        (OctonionicCompactPhaseAudit.slice realProbe) =
      kernelAngle (KernelJetCarrier.kernel compact p) inputProbe realProbe)
    (htarget : overlap (H := H) (OctonionicCompactPhaseAudit.slice rootProbe)
        (OctonionicCompactPhaseAudit.slice realProbe) =
      kernelAngle (KernelJetCarrier.kernel compact p) rootProbe realProbe) : False := by
  obtain ⟨hmove, hfix⟩ := octonionic_probe_transport
  have h := overlap_of_two_fibers U
    (OctonionicCompactPhaseAudit.slice inputProbe)
    (OctonionicCompactPhaseAudit.slice realProbe)
    (OctonionicCompactPhaseAudit.slice rootProbe)
    (OctonionicCompactPhaseAudit.slice realProbe) hi hr ht hr
    (by simpa only [hmove] using hinput)
    (by simpa only [hfix] using hreal)
  exact pair_ne compact p hp (hsource.symm.trans (h.trans htarget))
end CandidateProbes

#print axioms overlap_eq_kernel
#print axioms overlap_of_two_fibers
