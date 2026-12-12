import Concise.PowerCertificateCoreDraft
import Concise.IncidenceCoordinates
import Concise.CarriedCertificate

/-!
Finite composition of actual unit/multiplication incidence recipes. The supplied
coefficient plan supplies each semantic step; no old power or multiplication
coordinate/readout theorem is used in the generic route. Exponents are external
Nat indices; the inherited sentence stores only the finite coefficient plan.
Complex-field laws, Nat induction, node validity and actual-frame transport
remain semantic foundations. The full calibrated projective extension is used.
-/
noncomputable section
set_option maxHeartbeats 800000
namespace Concise.PowerCertificateSemanticsDraft
open Matrix ProjectiveArithmetic ProjectiveArithmetic.Construction

/-- Actual incidence syntax, before any scalar interpretation. -/
def powerConstruction : Nat → Construction .point
  | 0 => I
  | n + 1 => mulRecipe (powerConstruction n) A

theorem unit_exact_syntax : IncidenceCoordinates.geometryConstruction
    IncidenceCertificateCore.I = I := rfl

theorem unit_of_formula (x y : ℂ)
    (h : CubicCheckerCore.Holds PowerCertificateCoreDraft.unitFormula) :
    eval (coordinates x y) I = numberPoint 1 := by
  have ht := PowerCertificateCoreDraft.unit_of_formula KernelFromCore.complexInterpretation x y h
  have hv := IncidenceCoordinates.vector_of_balanced x y PowerCertificateCoreDraft.unitOutput
    PowerCertificateCoreDraft.unitTarget ht
  change IncidenceCoordinates.vectorValue x y
    (IncidenceCertificateCore.eval IncidenceCertificateCore.symbolicFrame IncidenceCertificateCore.I) = _ at hv
  rw [IncidenceCoordinates.construction_meaning, unit_exact_syntax] at hv
  exact hv.trans (by simp [IncidenceCoordinates.vectorValue, PowerCertificateCoreDraft.unitTarget,
    IncidenceCoordinates.value_one, IncidenceCoordinates.value_zero, numberPoint])

/-- Substitution composes evaluations, without expanding symbolic coefficients. -/
theorem eval_mulRecipe (p q : H) (e : Construction .point) :
    eval (frame p q) (mulRecipe e A) =
      eval (frame (eval (frame p q) e) p) mulConstruction := by
  simp only [mulRecipe, mulConstruction, raise, upper, I, U, xAxis, yAxis, infinity,
    O, X, Y, S, A, B, eval, frame]

theorem valid_mulRecipe (p q : H) (e : Construction .point)
    (he : Valid (frame p q) e)
    (hm : Valid (frame (eval (frame p q) e) p) mulConstruction) :
    Valid (frame p q) (mulRecipe e A) := by
  have hn := valid_nonzero he
  simp only [mulRecipe, mulConstruction, raise, upper, I, U, xAxis, yAxis, infinity,
    O, X, Y, S, A, B, Valid, eval, frame] at hm ⊢
  tauto

theorem power_of_formula (n : Nat) (x y : ℂ)
    (h : CubicCheckerCore.Holds (PowerCertificateCoreDraft.formula n)) :
    eval (frame (numberPoint x) (numberPoint y)) (powerConstruction n) = numberPoint (x ^ n) := by
  induction n with
  | zero => simpa only [powerConstruction, pow_zero] using unit_of_formula x y h
  | succ n ih =>
    change eval (frame (numberPoint x) (numberPoint y)) (mulRecipe (powerConstruction n) A) = _
    rw [eval_mulRecipe, ih h.1]
    exact (IncidenceCoordinates.multiplication_of_formula (x ^ n) x h.2).trans
      (congrArg numberPoint (pow_succ x n).symm)

theorem power_valid_of_formula (n : Nat) (x y : ℂ)
    (h : CubicCheckerCore.Holds (PowerCertificateCoreDraft.formula n)) :
    Valid (frame (numberPoint x) (numberPoint y)) (powerConstruction n) := by
  induction n with
  | zero =>
    simp [powerConstruction, I, xAxis, O, X, Y, S, Valid, eval, frame,
      cross_apply, Matrix.cons_eq_zero_iff]
  | succ n ih =>
    apply valid_mulRecipe _ _ _ (ih h.1)
    rw [power_of_formula n x y h.1]
    exact mul_valid (x ^ n) x

/-- Every finite representative, with its original nonzero homogeneous scale. -/
theorem power_representatives_of_formula (p q : Number) (n : Nat)
    (h : CubicCheckerCore.Holds (PowerCertificateCoreDraft.formula n)) :
    Valid (frame p.val q.val) (powerConstruction n) ∧
      Equivalent (numberPoint (readout p ^ n)) (eval (frame p.val q.val) (powerConstruction n)) := by
  have he := frame_equivalent (number_equivalent p) (number_equivalent q)
  refine ⟨(valid_equivalent he _).mp (power_valid_of_formula n _ _ h), ?_⟩
  have hv := eval_equivalent he (powerConstruction n)
  rw [power_of_formula n _ _ h] at hv
  exact hv

/-- A separate data wrapper identifies the existing Nat-recursive operation.
It is not used to establish the generic coefficient-plan semantics. -/
theorem power_data (p : Number) (n : Nat) :
    eval (frame p.val p.val) (powerConstruction n) = (ProjectiveArithmetic.power p n).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change eval (frame p.val p.val) (mulRecipe (powerConstruction n) A) = _
    rw [eval_mulRecipe, ih]
    rfl

variable {compact : Bool} {Index : Type*}

/-- Evaluation in the actual admitted frame; no scalar answer defines the data. -/
def statePower (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) (p : H) (n : Nat) : H :=
  eval (CarriedArithmetic.stateFrame s hs p p) (powerConstruction n)

theorem carried_power_of_formula
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) (x : ℂ) (n : Nat)
    (h : CubicCheckerCore.Holds (PowerCertificateCoreDraft.formula n)) :
    Valid (CarriedArithmetic.stateFrame s hs
        (CarriedArithmetic.stateEquiv s hs (numberPoint x))
        (CarriedArithmetic.stateEquiv s hs (numberPoint x))) (powerConstruction n) ∧
      Equivalent (CarriedArithmetic.stateEquiv s hs (numberPoint (x ^ n)))
        (statePower s hs (CarriedArithmetic.stateEquiv s hs (numberPoint x)) n) := by
  have hc := CarriedArithmetic.carried_construction s hs (numberPoint x) (numberPoint x)
    (powerConstruction n) (power_valid_of_formula n x x h)
  have he := hc.2
  change Equivalent (CarriedArithmetic.stateEquiv s hs
    (eval (frame (numberPoint x) (numberPoint x)) (powerConstruction n))) _ at he
  rw [power_of_formula n x x h] at he
  exact ⟨hc.1, he⟩

/-- Recursing over the existing carried multiplication retains its actual data. -/
def representativePower
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s)
    (p : CarriedInterpretation.Representative s hs) : Nat → CarriedInterpretation.Representative s hs
  | 0 => CarriedInterpretation.unitRepresentative s hs
  | n + 1 => CarriedInterpretation.representativeMul s hs (representativePower s hs p n) p

theorem state_eval_mulRecipe
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) (p : H)
    (e : Construction .point) :
    eval (CarriedArithmetic.stateFrame s hs p p) (mulRecipe e A) =
      CarriedArithmetic.stateMul s hs (eval (CarriedArithmetic.stateFrame s hs p p) e) p := by
  simp only [mulRecipe, mulConstruction, raise, upper, I, U, xAxis, yAxis, infinity,
    O, X, Y, S, A, B, eval, CarriedArithmetic.stateFrame, CarriedArithmetic.stateMul]

/-- Exact actual-vector identity, separate from generic semantic correctness. -/
theorem representativePower_data
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s)
    (p : CarriedInterpretation.Representative s hs) (n : Nat) :
    statePower s hs p.val n = (representativePower s hs p n).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change eval (CarriedArithmetic.stateFrame s hs p.val p.val) (mulRecipe (powerConstruction n) A) = _
    rw [state_eval_mulRecipe]
    change CarriedArithmetic.stateMul s hs (statePower s hs p.val n) p.val = _
    rw [ih]
    rfl

open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open SolutionMembership

def formula (n : Nat) : NFormula := CubicCheckerBridge.sentence (PowerCertificateCoreDraft.formula n)
def code (n : Nat) : Nat := ProductSolution.code (PowerCertificateCoreDraft.certificate n)

theorem code_accepted (n : Nat) : checkTraceProofCode (code n) (encodeNFormula (formula n)) = true :=
  ProductSolution.code_accepted _ _ (PowerCertificateCoreDraft.accepted n)

theorem formula_of_accepted (n q : Nat)
    (h : checkTraceProofCode q (encodeNFormula (formula n)) = true) :
    CubicCheckerCore.Holds (PowerCertificateCoreDraft.formula n) :=
  (CubicCheckerBridge.sentence_meaning (fun _ => 0) _).1
    (checkTraceProofCode_sound_number q (formula n) h (fun _ => 0))

theorem carried_power_of_accepted
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) (x : ℂ) (n q : Nat)
    (h : checkTraceProofCode q (encodeNFormula (formula n)) = true) :
    Valid (CarriedArithmetic.stateFrame s hs
        (CarriedArithmetic.stateEquiv s hs (numberPoint x))
        (CarriedArithmetic.stateEquiv s hs (numberPoint x))) (powerConstruction n) ∧
      Equivalent (CarriedArithmetic.stateEquiv s hs (numberPoint (x ^ n)))
        (statePower s hs (CarriedArithmetic.stateEquiv s hs (numberPoint x)) n) :=
  carried_power_of_formula s hs x n (formula_of_accepted n q h)

theorem carried_power_finite_of_formula
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) (x : ℂ) (n : Nat)
    (h : CubicCheckerCore.Holds (PowerCertificateCoreDraft.formula n)) :
    (CarriedArithmetic.stateEquiv s hs).symm
        (statePower s hs (CarriedArithmetic.stateEquiv s hs (numberPoint x)) n) 0 ≠ 0 ∧
      (CarriedArithmetic.stateEquiv s hs).symm
        (statePower s hs (CarriedArithmetic.stateEquiv s hs (numberPoint x)) n) 2 = 0 := by
  have he := CarriedInterpretation.equivalent_map (CarriedArithmetic.stateEquiv s hs).symm
    (carried_power_of_formula s hs x n h).2
  simp only [LinearEquiv.symm_apply_apply] at he
  exact finite_of_equivalent he

/-- The point's data is actual incidence evaluation; supplied coefficient truth
is used only to prove that this same data lies in the finite carried line. -/
def checkedRepresentative
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) (x : ℂ) (n : Nat)
    (h : CubicCheckerCore.Holds (PowerCertificateCoreDraft.formula n)) :
    CarriedInterpretation.Representative s hs :=
  ⟨statePower s hs (CarriedArithmetic.stateEquiv s hs (numberPoint x)) n,
    carried_power_finite_of_formula s hs x n h⟩

theorem checkedRepresentative_readout
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) (x : ℂ) (n : Nat)
    (h : CubicCheckerCore.Holds (PowerCertificateCoreDraft.formula n)) :
    CarriedInterpretation.readout s hs
      (CarriedInterpretation.classOf s hs (checkedRepresentative s hs x n h)) = x ^ n := by
  have he := CarriedInterpretation.equivalent_map (CarriedArithmetic.stateEquiv s hs).symm
    (carried_power_of_formula s hs x n h).2
  simp only [LinearEquiv.symm_apply_apply] at he
  exact readout_of_equivalent he

end Concise.PowerCertificateSemanticsDraft
