import Drk.Papers.NoFreeParameters.EvaluationFiberInverterObstruction

/-! Finite-root tests on the WHOLE scalar RKHS. No continuous family, phase
multiplier, or invariant finite section carrier is supplied. The same-kernel
restriction and complete evaluation-fiber correspondence remain explicit.
The identity example checks that squaring alone is not declared impossible. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL.EvaluationFiberInverterObstruction

section
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

-- Identity isometry and identity labels satisfy the entire root-square
-- conclusion in arbitrary carrier dimension: a conjugating nonreal action
-- is essential for the later contradiction.
example (o : X) (hzero : ∀ x, RKHS.kernel H x o 1 = 1) :
    ∀ x y, RKHS.kernel H ((Equiv.refl X) ((Equiv.refl X) x))
      ((Equiv.refl X) ((Equiv.refl X) y)) 1 = RKHS.kernel H x y 1 := by
  exact square_exact_kernel o hzero (LinearIsometryEquiv.refl ℝ H)
    (Equiv.refl X) rfl (fun _ _ => Iff.rfl)

end

section QuaternionicSingleCoordinate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    [RKHS ℂ H (Drk.FPL.QuaternionicBoundaryObstruction.Horizontal 1) ℂ]

local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

-- A full single quaternionic coordinate already contains the explicit real
-- four-dimensional reference slice. No m≥2 assumption is needed here.
example (hzero : ∀ x, RKHS.kernel H x 0 1 = 1) (U : H ≃ₗᵢ[ℝ] H)
    (hnull : ∀ x f, f x = 0 ↔
      (U f) (Drk.FPL.QuaternionicInverterSquare.inverterRoot 1 x) = 0)
    (hK : ∀ z w, RKHS.kernel H
      (Drk.FPL.QuaternionicInverterSquare.slice (0 : Fin 1) z)
      (Drk.FPL.QuaternionicInverterSquare.slice (0 : Fin 1) w) 1 =
        Drk.FPL.KernelJetCarrier.kernel true 3 z w) : False :=
  quaternionic_root_excluded (0 : Fin 1) hzero U hnull hK

end QuaternionicSingleCoordinate

section OctonionicProductRoot
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    [RKHS ℂ H Drk.FPL.OctonionicBoundaryObstruction.Horizontal ℂ]

local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

-- This uses the calculated automorphism of the actual Fano product; no
-- multiplication of unit octonions is being treated as a group action.
example (hzero : ∀ x, RKHS.kernel H x 0 1 = 1) (U : H ≃ₗᵢ[ℝ] H)
    (hnull : ∀ x f, f x = 0 ↔
      (U f) (Drk.FPL.OctonionicInverterSquare.inverterRoot x) = 0)
    (hK : ∀ z w, RKHS.kernel H
      (Drk.FPL.OctonionicCompactPhaseAudit.slice z)
      (Drk.FPL.OctonionicCompactPhaseAudit.slice w) 1 =
        Drk.FPL.KernelJetCarrier.kernel true 3 z w) : False :=
  octonionic_root_excluded hzero U hnull hK

end OctonionicProductRoot

#print axioms square_exact_kernel
#print axioms no_conjugating_slice_square
#print axioms quaternionic_root_excluded
#print axioms octonionic_root_excluded
