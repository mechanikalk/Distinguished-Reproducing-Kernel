import Concise.ProjectiveArithmetic
import Concise.LogicTransport
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
Incidence arithmetic in the actual admitted state's carried homogeneous frame.
The point action is a linear equivalence; lines use its inverse dual action,
represented as covectors by the bilinear dot pairing. They are not transported
as point vectors. Incidence uniqueness proves covariance of genuine joins and
meets, including preservation of every intermediate nonzero condition.

The calibration uses the three specific carried vector lifts and their sum.
It supplies no additional free frame parameter, but uses the preexisting module
addition; three projective rays alone would not determine this fourth point.
The operations themselves remain evaluations of the actual join/meet recipes.
No arithmetic answer is used to define their outputs.

Both signed homogeneous carriers are covered. The noncompact arithmetic still
uses the full projective extension, including ideal/exterior points, rather
than claiming closure inside the CH2 ball. This is model-level geometric
recovery and transport, not elimination of the complex/module foundation.
-/

noncomputable section
namespace Concise.CarriedArithmetic

open Matrix ProjectiveArithmetic ProjectiveArithmetic.Construction
open Drk.FPL GlobalReturnSuccessor IntrinsicPhaseSuccessor
open scoped BigOperators

/-- Covectors act contragrediently: l is pulled back along the inverse point map. -/
def covectorAction (E : H ≃ₗ[ℂ] H) : H ≃ₗ[ℂ] H :=
  (dotProductEquiv ℂ (Fin 3)).trans
    (E.symm.dualMap.trans (dotProductEquiv ℂ (Fin 3)).symm)

theorem pairing_transport (E : H ≃ₗ[ℂ] H) (p l : H) :
    E p ⬝ᵥ covectorAction E l = p ⬝ᵥ l := by
  rw [dotProduct_comm (E p)]
  change ((dotProductEquiv ℂ (Fin 3)) (covectorAction E l)) (E p) = p ⬝ᵥ l
  simp only [covectorAction, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
  exact dotProduct_comm l p

theorem incidence_transport (E : H ≃ₗ[ℂ] H) (p l : H) :
    Incident (E p) (covectorAction E l) ↔ Incident p l := by
  unfold Incident
  rw [pairing_transport]

theorem linear_nonzero (E : H ≃ₗ[ℂ] H) {p : H} (h : p ≠ 0) : E p ≠ 0 := by
  intro hz
  apply h
  apply E.injective
  simpa only [map_zero] using hz

theorem linear_cross_nonzero (E : H ≃ₗ[ℂ] H) {p q : H}
    (h : crossProduct p q ≠ 0) : crossProduct (E p) (E q) ≠ 0 := by
  apply crossProduct_ne_zero_iff_linearIndependent.mpr
  have hi := (crossProduct_ne_zero_iff_linearIndependent.mp h).map'
    E.toLinearMap (LinearMap.ker_eq_bot.mpr E.injective)
  have hf : (E.toLinearMap ∘ ![p, q]) = ![E p, E q] := by
    funext i
    fin_cases i <;> rfl
  rw [hf] at hi
  exact hi

theorem join_transport (E : H ≃ₗ[ℂ] H) {p q : H} (h : crossProduct p q ≠ 0) :
    Equivalent (covectorAction E (crossProduct p q)) (crossProduct (E p) (E q)) := by
  apply equivalent_symm
  exact join_unique (linear_cross_nonzero E h) (linear_nonzero (covectorAction E) h)
    ((incidence_transport E p _).mpr (join_incident_left p q))
    ((incidence_transport E q _).mpr (join_incident_right p q))

theorem meet_transport (E : H ≃ₗ[ℂ] H) {l m : H} (h : crossProduct l m ≠ 0) :
    Equivalent (E (crossProduct l m))
      (crossProduct (covectorAction E l) (covectorAction E m)) := by
  apply equivalent_symm
  exact meet_unique (linear_cross_nonzero (covectorAction E) h) (linear_nonzero E h)
    ((incidence_transport E _ l).mpr (meet_incident_left l m))
    ((incidence_transport E _ m).mpr (meet_incident_right l m))

def typedAction (E : H ≃ₗ[ℂ] H) : Kind → H ≃ₗ[ℂ] H
  | .point => E
  | .line => covectorAction E

/-- Every node in the incidence tree transforms with the correct variance. -/
theorem construction_transport (E : H ≃ₗ[ℂ] H) {ρ σ : Atom → H}
    (hAtoms : ∀ a, Equivalent (E (ρ a)) (σ a)) {k : Kind} (e : Construction k) :
    Valid ρ e → Valid σ e ∧ Equivalent (typedAction E k (eval ρ e)) (eval σ e) := by
  induction e with
  | atom a =>
      intro h
      exact ⟨(equivalent_nonzero (hAtoms a)).mp (linear_nonzero E h), hAtoms a⟩
  | join p q hp hq =>
      intro h
      obtain ⟨hvp, hep⟩ := hp h.1
      obtain ⟨hvq, heq⟩ := hq h.2.1
      have he := equivalent_trans (join_transport E h.2.2) (equivalent_cross hep heq)
      exact ⟨⟨hvp, hvq, (equivalent_nonzero he).mp
        (linear_nonzero (covectorAction E) h.2.2)⟩, he⟩
  | meet p q hp hq =>
      intro h
      obtain ⟨hvp, hep⟩ := hp h.1
      obtain ⟨hvq, heq⟩ := hq h.2.1
      have he := equivalent_trans (meet_transport E h.2.2) (equivalent_cross hep heq)
      exact ⟨⟨hvp, hvq, (equivalent_nonzero he).mp (linear_nonzero E h.2.2)⟩, he⟩

variable {compact : Bool} {Index : Type*}

def stateEquiv (s : State compact Index) (hs : GluedAdmitted compact Index s) : H ≃ₗ[ℂ] H :=
  CompatibleLogic.frameEquiv s.phase s.direction hs.2.1 hs.2.2

/-- No extra frame is chosen: use the actual state's three vector lifts, and
their specified sum as the fourth calibration point. -/
def stateFrame (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (p q : H) : Atom → H
  | .origin => LogicTransport.stateVector s hs 0
  | .xInfinity => LogicTransport.stateVector s hs 1
  | .yInfinity => LogicTransport.stateVector s hs 2
  | .calibration => LogicTransport.stateVector s hs 0 + LogicTransport.stateVector s hs 1 +
      LogicTransport.stateVector s hs 2
  | .left => p
  | .right => q

theorem stateFrame_model (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (p q : H) (a : Atom) :
    stateFrame s hs (stateEquiv s hs p) (stateEquiv s hs q) a =
      stateEquiv s hs (ProjectiveArithmetic.frame p q a) := by
  cases a
  case origin =>
    change stateEquiv s hs (CompatibleLogic.axis 0) = stateEquiv s hs ![1, 0, 0]
    congr 1
    ext i
    fin_cases i <;> simp [CompatibleLogic.axis]
  case xInfinity =>
    change stateEquiv s hs (CompatibleLogic.axis 1) = stateEquiv s hs ![0, 1, 0]
    congr 1
    ext i
    fin_cases i <;> simp [CompatibleLogic.axis]
  case yInfinity =>
    change stateEquiv s hs (CompatibleLogic.axis 2) = stateEquiv s hs ![0, 0, 1]
    congr 1
    ext i
    fin_cases i <;> simp [CompatibleLogic.axis]
  case calibration =>
    change stateEquiv s hs (CompatibleLogic.axis 0) + stateEquiv s hs (CompatibleLogic.axis 1) +
      stateEquiv s hs (CompatibleLogic.axis 2) = stateEquiv s hs ![1, 1, 1]
    rw [← map_add, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp [CompatibleLogic.axis]
  case left => rfl
  case right => rfl

/-- The comparison is proved after evaluating the original incidence recipes. -/
theorem carried_construction (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (p q : H) {k : Kind} (e : Construction k) (hv : Valid (ProjectiveArithmetic.frame p q) e) :
    Valid (stateFrame s hs (stateEquiv s hs p) (stateEquiv s hs q)) e ∧
      Equivalent (typedAction (stateEquiv s hs) k (eval (ProjectiveArithmetic.frame p q) e))
        (eval (stateFrame s hs (stateEquiv s hs p) (stateEquiv s hs q)) e) := by
  apply construction_transport (stateEquiv s hs) (e := e) _ hv
  intro a
  rw [stateFrame_model]
  exact equivalent_refl _

def stateAdd (s : State compact Index) (hs : GluedAdmitted compact Index s) (p q : H) : H :=
  eval (stateFrame s hs p q) addConstruction

def stateNeg (s : State compact Index) (hs : GluedAdmitted compact Index s) (p : H) : H :=
  eval (stateFrame s hs p p) negConstruction

def stateSub (s : State compact Index) (hs : GluedAdmitted compact Index s) (p q : H) : H :=
  eval (stateFrame s hs p q) subConstruction

def stateMul (s : State compact Index) (hs : GluedAdmitted compact Index s) (p q : H) : H :=
  eval (stateFrame s hs p q) mulConstruction

theorem state_add_model (s : State compact Index) (hs : GluedAdmitted compact Index s) (a b : ℂ) :
    Equivalent (stateEquiv s hs (numberPoint (a + b)))
      (stateAdd s hs (stateEquiv s hs (numberPoint a)) (stateEquiv s hs (numberPoint b))) := by
  have h := (carried_construction s hs (numberPoint a) (numberPoint b)
    addConstruction (IncidenceValidity.addition_of_accepted a b
      IncidenceCertificateCore.additionCertificate IncidenceCertificateCore.addition_accepted)).2
  change Equivalent (stateEquiv s hs (eval (coordinates a b) addConstruction)) _ at h
  rw [add_coordinates] at h
  exact h

theorem state_mul_model (s : State compact Index) (hs : GluedAdmitted compact Index s) (a b : ℂ) :
    Equivalent (stateEquiv s hs (numberPoint (a * b)))
      (stateMul s hs (stateEquiv s hs (numberPoint a)) (stateEquiv s hs (numberPoint b))) := by
  have h := (carried_construction s hs (numberPoint a) (numberPoint b)
    mulConstruction (IncidenceValidity.multiplication_of_accepted a b
      IncidenceCertificateCore.multiplicationCertificate IncidenceCertificateCore.multiplication_accepted)).2
  change Equivalent (stateEquiv s hs (eval (coordinates a b) mulConstruction)) _ at h
  rw [mul_coordinates] at h
  exact h

theorem state_neg_model (s : State compact Index) (hs : GluedAdmitted compact Index s) (a : ℂ) :
    Equivalent (stateEquiv s hs (numberPoint (-a)))
      (stateNeg s hs (stateEquiv s hs (numberPoint a))) := by
  have h := (carried_construction s hs (numberPoint a) (numberPoint a)
    negConstruction (IncidenceValidity.negation_of_accepted a a
      IncidenceNegSubCore.negationCertificate IncidenceNegSubCore.negation_accepted)).2
  change Equivalent (stateEquiv s hs (eval (coordinates a a) negConstruction)) _ at h
  rw [neg_coordinates] at h
  exact h

theorem state_sub_model (s : State compact Index) (hs : GluedAdmitted compact Index s) (a b : ℂ) :
    Equivalent (stateEquiv s hs (numberPoint (a - b)))
      (stateSub s hs (stateEquiv s hs (numberPoint a)) (stateEquiv s hs (numberPoint b))) := by
  have h := (carried_construction s hs (numberPoint a) (numberPoint b)
    subConstruction (IncidenceValidity.subtraction_of_accepted a b
      IncidenceNegSubCore.subtractionCertificate IncidenceNegSubCore.subtraction_accepted)).2
  change Equivalent (stateEquiv s hs (eval (coordinates a b) subConstruction)) _ at h
  rw [sub_coordinates] at h
  exact h

theorem state_arithmetic_valid (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (a b : ℂ) :
    Valid (stateFrame s hs (stateEquiv s hs (numberPoint a)) (stateEquiv s hs (numberPoint b)))
      addConstruction ∧
    Valid (stateFrame s hs (stateEquiv s hs (numberPoint a)) (stateEquiv s hs (numberPoint a)))
      negConstruction ∧
    Valid (stateFrame s hs (stateEquiv s hs (numberPoint a)) (stateEquiv s hs (numberPoint b)))
      subConstruction ∧
    Valid (stateFrame s hs (stateEquiv s hs (numberPoint a)) (stateEquiv s hs (numberPoint b)))
      mulConstruction :=
  ⟨(carried_construction s hs _ _ _ (IncidenceValidity.addition_of_accepted a b
      IncidenceCertificateCore.additionCertificate IncidenceCertificateCore.addition_accepted)).1,
    (carried_construction s hs _ _ _ (IncidenceValidity.negation_of_accepted a a
      IncidenceNegSubCore.negationCertificate IncidenceNegSubCore.negation_accepted)).1,
    (carried_construction s hs _ _ _ (IncidenceValidity.subtraction_of_accepted a b
      IncidenceNegSubCore.subtractionCertificate IncidenceNegSubCore.subtraction_accepted)).1,
    (carried_construction s hs _ _ _ (IncidenceValidity.multiplication_of_accepted a b
      IncidenceCertificateCore.multiplicationCertificate IncidenceCertificateCore.multiplication_accepted)).1⟩

/-- Each atom of the new calibration is the actual event image of the old one. -/
theorem event_frame (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (p q : H) (a : Atom) :
    LogicTransport.eventLinear s (stateFrame s hs p q a) =
      stateFrame (LogicTransport.next s) (LogicTransport.next_admitted hs)
        (LogicTransport.eventLinear s p) (LogicTransport.eventLinear s q) a := by
  cases a <;> simp only [stateFrame, map_add, LogicTransport.event_frame_vector]

/-- Actual-event covariance and legality for the whole typed construction tree. -/
theorem event_construction (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (p q : H) {k : Kind} (e : Construction k) (hv : Valid (stateFrame s hs p q) e) :
    Valid (stateFrame (LogicTransport.next s) (LogicTransport.next_admitted hs)
      (LogicTransport.eventLinear s p) (LogicTransport.eventLinear s q)) e ∧
    Equivalent (typedAction (LogicTransport.eventEquiv s hs) k (eval (stateFrame s hs p q) e))
      (eval (stateFrame (LogicTransport.next s) (LogicTransport.next_admitted hs)
        (LogicTransport.eventLinear s p) (LogicTransport.eventLinear s q)) e) := by
  apply construction_transport (LogicTransport.eventEquiv s hs) (e := e) _ hv
  intro a
  change Equivalent (LogicTransport.eventLinear s (stateFrame s hs p q a)) _
  rw [event_frame]
  exact equivalent_refl _

theorem actual_add_transport (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (p q : H) (hv : Valid (stateFrame s hs p q) addConstruction) :
    Equivalent (LogicTransport.eventLinear s (stateAdd s hs p q))
      (stateAdd (LogicTransport.next s) (LogicTransport.next_admitted hs)
        (LogicTransport.eventLinear s p) (LogicTransport.eventLinear s q)) :=
  (event_construction s hs p q addConstruction hv).2

theorem actual_mul_transport (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (p q : H) (hv : Valid (stateFrame s hs p q) mulConstruction) :
    Equivalent (LogicTransport.eventLinear s (stateMul s hs p q))
      (stateMul (LogicTransport.next s) (LogicTransport.next_admitted hs)
        (LogicTransport.eventLinear s p) (LogicTransport.eventLinear s q)) :=
  (event_construction s hs p q mulConstruction hv).2

theorem actual_neg_transport (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (p : H) (hv : Valid (stateFrame s hs p p) negConstruction) :
    Equivalent (LogicTransport.eventLinear s (stateNeg s hs p))
      (stateNeg (LogicTransport.next s) (LogicTransport.next_admitted hs)
        (LogicTransport.eventLinear s p)) :=
  (event_construction s hs p p negConstruction hv).2

theorem actual_sub_transport (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (p q : H) (hv : Valid (stateFrame s hs p q) subConstruction) :
    Equivalent (LogicTransport.eventLinear s (stateSub s hs p q))
      (stateSub (LogicTransport.next s) (LogicTransport.next_admitted hs)
        (LogicTransport.eventLinear s p) (LogicTransport.eventLinear s q)) :=
  (event_construction s hs p q subConstruction hv).2

/-- The carried-frame form is precisely the already used signed rank-three form. -/
theorem signedPairing_eq (face : Bool) (x y : H) :
    CompatibleLogic.signedPairing face x y = HermitianCycles.signedHermitian face x y := by
  cases face <;>
    simp [CompatibleLogic.signedPairing, ProjectiveKernelTransport.carrierForm,
      CompactHomogeneousReturn.toCarrier, KernelJetCarrier.overlap, Fin.sum_univ_two,
      HermitianCycles.signedHermitian, _root_.sub_eq_add_neg]

theorem state_pairing (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (face : Bool) (p q : H) :
    HermitianCycles.signedHermitian face (stateEquiv s hs p) (stateEquiv s hs q) =
      HermitianCycles.signedHermitian face p q := by
  simp only [← signedPairing_eq]
  exact CompatibleLogic.frameEquiv_preserves_pairing s.phase s.direction hs.2.1 hs.2.2 face p q

theorem state_interior (s : State compact Index) (hs : GluedAdmitted compact Index s) (p : H) :
    Interior (stateEquiv s hs p) ↔ Interior p := by
  unfold Interior
  rw [state_pairing]

theorem state_ideal (s : State compact Index) (hs : GluedAdmitted compact Index s) (p : H) :
    Ideal (stateEquiv s hs p) ↔ Ideal p := by
  unfold ProjectiveArithmetic.Ideal Isotropic
  rw [state_pairing]
  exact and_congr (by simp) Iff.rfl

theorem state_exterior (s : State compact Index) (hs : GluedAdmitted compact Index s) (p : H) :
    Exterior (stateEquiv s hs p) ↔ Exterior p := by
  unfold Exterior
  rw [state_pairing]

theorem state_number_self (s : State compact Index) (hs : GluedAdmitted compact Index s) (a : ℂ) :
    HermitianCycles.signedHermitian false (stateEquiv s hs (numberPoint a))
      (stateEquiv s hs (numberPoint a)) = ((1 - Complex.normSq a : ℝ) : ℂ) := by
  rw [state_pairing, numberPoint_self]

/-- The actual number line meets the noncompact ball, boundary, and exterior
exactly according to its readout norm; the ideal representative is nonzero. -/
theorem state_number_domains (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (a : ℂ) :
    (Interior (stateEquiv s hs (numberPoint a)) ↔ Complex.normSq a < 1) ∧
    (Ideal (stateEquiv s hs (numberPoint a)) ↔ Complex.normSq a = 1) ∧
    (Exterior (stateEquiv s hs (numberPoint a)) ↔ 1 < Complex.normSq a) :=
  ⟨(state_interior s hs _).trans (numberPoint_interior a),
    (state_ideal s hs _).trans (numberPoint_ideal a),
    (state_exterior s hs _).trans (numberPoint_exterior a)⟩

/-- Finite inputs need not have an interior sum. The result belongs to the ball
exactly when the computed coordinate satisfies the displayed bound. -/
theorem state_add_interior (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (a b : ℂ) :
    Interior (stateAdd s hs (stateEquiv s hs (numberPoint a)) (stateEquiv s hs (numberPoint b))) ↔
      Complex.normSq (a + b) < 1 :=
  (interior_equivalent (state_add_model s hs a b)).symm.trans
    ((state_interior s hs _).trans (numberPoint_interior _))

theorem state_neg_interior (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (a : ℂ) :
    Interior (stateNeg s hs (stateEquiv s hs (numberPoint a))) ↔ Complex.normSq (-a) < 1 :=
  (interior_equivalent (state_neg_model s hs a)).symm.trans
    ((state_interior s hs _).trans (numberPoint_interior _))

theorem state_sub_interior (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (a b : ℂ) :
    Interior (stateSub s hs (stateEquiv s hs (numberPoint a)) (stateEquiv s hs (numberPoint b))) ↔
      Complex.normSq (a - b) < 1 :=
  (interior_equivalent (state_sub_model s hs a b)).symm.trans
    ((state_interior s hs _).trans (numberPoint_interior _))

theorem state_mul_interior (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (a b : ℂ) :
    Interior (stateMul s hs (stateEquiv s hs (numberPoint a)) (stateEquiv s hs (numberPoint b))) ↔
      Complex.normSq (a * b) < 1 :=
  (interior_equivalent (state_mul_model s hs a b)).symm.trans
    ((state_interior s hs _).trans (numberPoint_interior _))

end Concise.CarriedArithmetic
