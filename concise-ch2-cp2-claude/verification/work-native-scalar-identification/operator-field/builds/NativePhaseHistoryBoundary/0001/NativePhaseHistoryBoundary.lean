import NativeGaussianJointModel

/-! A boundary of the actual encoded state relation: determinant phase is
preserved along every finite output history. Two explicit valid inputs with
phases 1 and -1 cannot lie on the same such history. This does not exclude a
separate gauge quotient or a global invariant notion of primitive solution. -/
namespace Concise.NativePhaseHistoryBoundary
open NativeGaussianRational NativeDatumPointGeometry NativeJointGenericSentence

abbrev State := NativeJointGenericSentence.State (Scalar := Scalar) (Index := Unit)

def phase (s : State) : Scalar := s.2.1

def Step (face : Bool) (s t : State) : Prop :=
  ∃ y, Relation scalarOps face s y ∧ y.2 = t

theorem step_preserves_phase (face : Bool) (s t : State) (h : Step face s t) :
    phase t = phase s := by
  obtain ⟨y,hy,rfl⟩ := h
  obtain ⟨v,_,hf⟩ := hy.2.2
  exact hf.2.2.1

def Reach (face : Bool) : Nat → State → State → Prop
  | 0,s,t => s = t
  | n+1,s,t => ∃ u, Step face s u ∧ Reach face n u t

theorem history_preserves_phase (face : Bool) (n : Nat) (s t : State)
    (h : Reach face n s t) : phase t = phase s := by
  induction n generalizing s t with
  | zero => exact congrArg phase h.symm
  | succ n ih =>
    obtain ⟨u,hs,ht⟩ := h
    exact (ih u t ht).trans (step_preserves_phase face s u hs)

def phaseState (face : Bool) (delta : Scalar) : State :=
  (kernel scalarOps face,(delta,(firstAxis,fun _ _ => zero)))

theorem phaseState_generated (face : Bool) (delta : Scalar) :
    Generated scalarOps face (phaseState face delta) := fun _ => ⟨[],rfl⟩

theorem phaseState_admitted (face : Bool) (delta : Scalar) (hd : PhaseUnit delta) :
    Admitted scalarOps face (phaseState face delta) := ⟨rfl,hd,firstAxis_unit⟩

theorem negative_phase_unit : PhaseUnit (neg one) := by
  change mul (star (neg one)) (neg one) = one
  rw [star_neg,star_one,neg_mul,one_mul,neg_neg]

theorem phases_distinct : one ≠ neg one := by
  intro h
  have hh := congrArg Scalar.re h
  change (1 : Rat) = -1 at hh
  grind

theorem two_distinct_admitted_inputs (face : Bool) :
    ∃ s t : State, s ≠ t ∧
      (Generated scalarOps face s ∧ Admitted scalarOps face s) ∧
      (Generated scalarOps face t ∧ Admitted scalarOps face t) := by
  refine ⟨phaseState face one,phaseState face (neg one),?_,
    ⟨phaseState_generated face one,phaseState_admitted face one one_phase_unit⟩,
    ⟨phaseState_generated face (neg one),phaseState_admitted face (neg one) negative_phase_unit⟩⟩
  exact fun h => phases_distinct (congrArg phase h)

theorem different_phases_separate_histories (face : Bool) (n : Nat) :
    ¬ Reach face n (phaseState face one) (phaseState face (neg one)) := by
  intro h
  exact phases_distinct (history_preserves_phase face n _ _ h).symm

/-- Each explicit phase input still has its own uniquely determined output. -/
theorem both_have_unique_outputs (face : Bool) :
    (∃ y, Relation scalarOps face (phaseState face one) y ∧
      ∀ z, Relation scalarOps face (phaseState face one) z → z = y) ∧
    (∃ y, Relation scalarOps face (phaseState face (neg one)) y ∧
      ∀ z, Relation scalarOps face (phaseState face (neg one)) z → z = y) := by
  exact ⟨NativeGaussianJointModel.full_sentence Unit ⟨face⟩ _
    ⟨phaseState_generated face one,phaseState_admitted face one one_phase_unit⟩,
    NativeGaussianJointModel.full_sentence Unit ⟨face⟩ _
    ⟨phaseState_generated face (neg one),phaseState_admitted face (neg one) negative_phase_unit⟩⟩

end Concise.NativePhaseHistoryBoundary
