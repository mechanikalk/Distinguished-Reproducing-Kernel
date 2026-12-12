import Drk.Papers.NoFreeParameters.CompactHomogeneousReturn
import Drk.Papers.NoFreeParameters.IntrinsicPhaseSuccessor

/-!
Geometric negation from two consecutive actual homogeneous quarter events.

The first event uses the input state's carried return. The second uses the
return recomputed from its actual successor. Admission proves that the same
generator is regenerated, so the already proved quadratic identifies the
composite with diag(1,-I): it fixes the distinguished denominator line L and
acts by negation on the tangent carrier E. The operation is defined by event
composition; its arithmetic coordinate description is a comparison theorem.

This is geometric recovery in the preexisting complex model. It does not
eliminate subtraction or complex arithmetic from transitive dependencies,
construct an abstract incidence plane, or assert a global projective topology.
No new return operator or quadratic law is supplied as a hypothesis.
-/

noncomputable section
namespace Concise.GeometricNegation

open Matrix Drk.FPL
open GlobalReturnSuccessor IntrinsicPhaseSuccessor CompactHomogeneousReturn

variable {compact : Bool} {Index : Type*}

/-- The actual state's homogeneous quarter event, fixing its denominator line. -/
def quarterEvent (s : State compact Index) (Z : Homogeneous) : Homogeneous :=
  lift (sharedReturn s.phase s.direction) Z

/-- Two consecutive actual events; the second return is read from the successor. -/
def geometricNegation (s : State compact Index) (Z : Homogeneous) : Homogeneous :=
  quarterEvent ((gluedProposal compact Index).successor s) (quarterEvent s Z)

/-- This homogeneous event is precisely the full carrier used by the actual rule. -/
theorem quarterEvent_eq_actual_carrier (s : State compact Index) (Z : Homogeneous) :
    toCarrier (quarterEvent s Z) =
      (fullCarrier s.phase s.direction).mulVec (toCarrier Z) :=
  lift_eq_fullCarrier s.phase s.direction Z

/-- The denominator coordinate is fixed before any admission hypothesis. -/
theorem quarterEvent_denominator (s : State compact Index) (Z : Homogeneous) :
    quarterEvent s Z 0 = Z 0 := rfl

/-- The distinguished homogeneous line is fixed pointwise by each event. -/
theorem quarterEvent_fixes_L (s : State compact Index) (a : ℂ) :
    quarterEvent s ![a, 0, 0] = ![a, 0, 0] := by
  simp [quarterEvent, lift, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Composition of the existing lifts agrees with matrix composition. -/
theorem lift_compose (U V : Matrix (Fin 2) (Fin 2) ℂ) (Z : Homogeneous) :
    lift U (lift V Z) = lift (U * V) Z := by
  have htail : (fun i : Fin 2 => lift V Z i.succ) =
      V.mulVec (fun i => Z i.succ) := by
    funext i
    fin_cases i <;> rfl
  change ![Z 0, (U.mulVec (fun i => lift V Z i.succ)) 0,
    (U.mulVec (fun i => lift V Z i.succ)) 1] = _
  rw [htail, Matrix.mulVec_mulVec]
  rfl

/-- Regeneration identifies the second event with the first carried generator. -/
theorem geometricNegation_eq_double_lift {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (Z : Homogeneous) :
    geometricNegation s Z =
      lift (sharedReturn s.phase s.direction)
        (lift (sharedReturn s.phase s.direction) Z) := by
  have hgen := glued_generator compact Index hs
  change sharedReturn ((gluedProposal compact Index).successor s).phase
      ((gluedProposal compact Index).successor s).direction =
    sharedReturn s.phase s.direction at hgen
  unfold geometricNegation quarterEvent
  rw [hgen]

/-- The calculated quadratic supplies the full two-event homogeneous action. -/
theorem geometricNegation_homogeneous {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (Z : Homogeneous) :
    geometricNegation s Z = ![Z 0, -Z 1, -Z 2] := by
  rw [geometricNegation_eq_double_lift hs, lift_compose]
  have hquad : sharedReturn s.phase s.direction * sharedReturn s.phase s.direction = -1 :=
    CarriedAnchorFrame.tangentGenerator_square hs.2.1 hs.2.2
  rw [hquad]
  simp [lift, Matrix.neg_mulVec, Matrix.one_mulVec]

/-- In the affine chart the actual two-event operation is ordinary negation. -/
theorem geometricNegation_affine {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (z : Vec) :
    geometricNegation s ![1, z 0, z 1] = ![1, (-z) 0, (-z) 1] := by
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Pi.neg_apply] using geometricNegation_homogeneous hs ![1, z 0, z 1]

/-- On the line framed by the carried direction, the coordinate a becomes -a. -/
theorem geometricNegation_frame_line {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (a : ℂ) :
    geometricNegation s ![1, (a • s.direction) 0, (a • s.direction) 1] =
      ![1, ((-a) • s.direction) 0, ((-a) • s.direction) 1] := by
  simpa only [neg_smul] using geometricNegation_affine hs (a • s.direction)

/-- Nonzero homogeneous representatives survive each actual quarter event. -/
theorem quarterEvent_ne_zero {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (Z : Homogeneous) (hZ : Z ≠ 0) :
    quarterEvent s Z ≠ 0 :=
  actual_lift_ne_zero s.phase s.direction hs.2.1 hs.2.2 Z hZ

/-- Both consecutive events preserve the domain of projective representatives. -/
theorem geometricNegation_ne_zero {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (Z : Homogeneous) (hZ : Z ≠ 0) :
    geometricNegation s Z ≠ 0 := by
  exact quarterEvent_ne_zero (glued_step_admitted compact Index hs)
    (quarterEvent s Z) (quarterEvent_ne_zero hs Z hZ)

/-- The recovered operation squares to the identity on the entire carrier. -/
theorem geometricNegation_involutive {s : State compact Index}
    (hs : GluedAdmitted compact Index s) : Function.Involutive (geometricNegation s) := by
  intro Z
  rw [geometricNegation_homogeneous hs, geometricNegation_homogeneous hs]
  ext i
  fin_cases i <;> simp

/-- No input information is lost by applying the recovered operation. -/
theorem geometricNegation_injective {s : State compact Index}
    (hs : GluedAdmitted compact Index s) : Function.Injective (geometricNegation s) :=
  (geometricNegation_involutive hs).injective

/-- The recovered operation is independent of the admitted state's phase
and direction, within the fixed L plus E homogeneous decomposition. -/
theorem geometricNegation_independent {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (Z : Homogeneous) : geometricNegation s Z = geometricNegation t Z := by
  rw [geometricNegation_homogeneous hs, geometricNegation_homogeneous ht]

/-- This is a nontrivial projective operation, unlike a global scalar -I.
The displayed nonzero representative is not sent to any scalar multiple of itself. -/
theorem geometricNegation_changes_ray {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    ¬ ∃ c : ℂ, geometricNegation s ![1, 1, 0] = c • (![1, 1, 0] : Homogeneous) := by
  rintro ⟨c, h⟩
  rw [geometricNegation_homogeneous hs] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, mul_one] at h0
  have hc : c = 1 := h0.symm
  norm_num [hc] at h1

end Concise.GeometricNegation
