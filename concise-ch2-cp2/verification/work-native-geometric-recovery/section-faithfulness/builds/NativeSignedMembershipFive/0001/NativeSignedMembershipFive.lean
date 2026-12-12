import NativeSignedMembership
import NativeCompletedInverseConclusions

/-! The same five proof numerals as in the earlier positive execution.
They can be checked in separate packets or coexist in one input. -/
noncomputable section
set_option genInjectivity false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace Concise.NativeSignedMembership
open NativeCompletedPointGeometry (Scalar)
open NativeJointSigned NativeJointSyntax NativeJointCodecs
open NativePositiveCertificates NativePositiveCodecs
open NativeInverseCertificates NativeInverseCodes
variable {I J : Type} {face : Bool}

inductive Five where
  | anisotropy | nonzeroTwo | halving | inverse | uniqueness

def formula : Five → Formula
  | .anisotropy => anisotropySentence
  | .nonzeroTwo => nonzeroTwoSentence
  | .halving => halvingSentence
  | .inverse => inverseSentence
  | .uniqueness => uniqueSentence

def proofCode : Five → Nat
  | .anisotropy => anisotropyProofCode
  | .nonzeroTwo => nonzeroTwoProofCode
  | .halving => halvingProofCode
  | .inverse => inverseProofCode
  | .uniqueness => uniqueProofCode

theorem five_accepted (c : Five) : checkCode (proofCode c) (encodeFormula (formula c))=true := by
  cases c with
  | anisotropy => exact anisotropy_code_accepted
  | nonzeroTwo => exact nonzeroTwo_code_accepted
  | halving => exact halving_code_accepted
  | inverse => exact inverse_code_accepted
  | uniqueness => exact unique_code_accepted

theorem five_members (f : Family (I ⊕ Nat)) (hf : Specified (I ⊕ Nat) f)
    (s : Input face I) (ρ : Nat → Scalar) (c : Five) :
    Member f s ρ (proofCode c) (formula c) :=
  (member_iff _ _ _ _ _).mpr ⟨hf,five_accepted c⟩

theorem common_source (face : Bool) (I : Type) (ρ : Nat → Scalar) :
    ∃ s : Input face I, ∀ c, Member (selected (I ⊕ Nat)) s ρ (proofCode c) (formula c) :=
  ⟨seed face I,five_members _ (selected_specified _) _ ρ⟩

/-- False denotes the formula cell, true the proof cell. -/
def fiveCells (slot : Five × Bool) : Scalar :=
  if slot.2 then (proofCode slot.1 : Scalar) else (encodeFormula (formula slot.1) : Scalar)

def FiveAt (s : Input face J) (slot : Five × Bool → J) : Prop :=
  ∀ c, content s (slot (c,false))=naturalSection face (encodeFormula (formula c)) ∧
    content s (slot (c,true))=naturalSection face (proofCode c) ∧
    Stored s (slot (c,false)) (slot (c,true))

theorem five_at_of_cells (s : Input face J) (slot : Five × Bool → J)
    (h : ∀ i, content s (slot i)=scalarSection face (fiveCells i)) : FiveAt s slot := by
  intro c
  have hi : content s (slot (c,false))=naturalSection face (encodeFormula (formula c)) :=
    h (c,false)
  have hj : content s (slot (c,true))=naturalSection face (proofCode c) := h (c,true)
  exact ⟨hi,hj,(stored_iff _ _ _ _ _ hi hj).mpr (five_accepted c)⟩

theorem five_at_holds {s : Input face J} {slot : Five × Bool → J}
    (h : FiveAt s slot) (c : Five) (L : Type) : Holds L (formula c) := by
  obtain ⟨hi,hj,hd⟩ := h c
  have hc := (stored_iff _ _ _ _ _ hi hj).mp hd
  obtain ⟨_,_,_,hv⟩ := accepted_decodes L _ _ hc
  exact hv

theorem five_history (f : Family (I ⊕ Five × Bool)) (hf : Specified _ f)
    (s : Input face I) (t : Nat) :
    let a := orbit (withCells s fiveCells) t
    sourceView a=orbit s t ∧ Event f a (successor a) ∧ FiveAt a Sum.inr := by
  dsimp only
  rw [orbit_cells]
  exact ⟨rfl,family_event _ hf _,five_at_of_cells _ _ (fun _ => rfl)⟩

end Concise.NativeSignedMembership
