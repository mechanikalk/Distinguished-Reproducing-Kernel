import NativeSignedMembershipFive
import NativeJointSpecificationCode

/-! The original joint sentence with its original proof encoding uses the
finite combined checker. The five other pairs retain the positive checker.
All twelve headers coexist in one generated admitted input on either sign. -/
noncomputable section
set_option genInjectivity false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace Concise.NativeSignedMembership
open NativeCompletedPointGeometry (Scalar)
open NativeCompletedDatumBridge (scalarOps)
open NativeJointSigned NativeJointCodecs NativeJointExtendedCodecs
open NativeJointSpecificationCode (formulaCode codec)
open NativeJointSpecificationCertificate (inferRule)
open NativeJointSentence (sentence)
variable {I J : Type} {face : Bool}

/-- This checker is exactly the previous finite combined checker. -/
def JointStored (s : Input face J) (i j : J) : Prop :=
  ∃ n q d, content s i=naturalSection face n ∧ content s j=naturalSection face q ∧
    decodeFormula n=some sentence ∧ decodeProof codec q=some d ∧
    NativeJointBooleanChecker.check inferRule d sentence=true ∧ Holds J sentence

theorem joint_stored_iff (s : Input face J) (i j : J) (q : Nat)
    (hi : content s i=naturalSection face formulaCode)
    (hj : content s j=naturalSection face q) :
    JointStored s i j ↔ NativeJointSpecificationCode.checkCode q formulaCode=true := by
  constructor
  · rintro ⟨n,r,d,hn,hr,hg,hd,hc,_⟩
    have hn' := natural_injective (hi.symm.trans hn)
    have hr' := natural_injective (hj.symm.trans hr)
    subst n
    subst r
    unfold NativeJointSpecificationCode.checkCode NativeJointBooleanProofCodecs.rawCheck
    rw [hd,hg]
    exact hc
  · intro h
    obtain ⟨d,hd,hc⟩ := NativeJointSpecificationCode.decoded_of_accepted h
    exact ⟨formulaCode,q,d,hi,hj,NativeJointSpecificationCode.formula_decodes,hd,hc,
      NativeCompletedJointMeaning.raw_of_accepted J d sentence hc⟩

theorem joint_from_stored {s : Input face J} {i j : J} (h : JointStored s i j)
    (L : Type) : NativeJointGenericSentence.Sentence scalarOps L := by
  obtain ⟨_,_,d,_,_,_,_,hc,_⟩ := h
  exact NativeCompletedJointMeaning.generic_of_accepted L d hc

abbrev SixIndex (I : Type) := (I ⊕ Five × Bool) ⊕ Nat

def sixPacket (s : Input face I) (ρ : Nat → Scalar) : Input face (SixIndex I) :=
  packet (withCells s fiveCells) ρ NativeJointSpecificationCode.proofCode formulaCode

def SixAt (a : Input face (SixIndex I)) : Prop :=
  FiveAt a (fun slot => .inl (.inr slot)) ∧
    content a (.inr 0)=naturalSection face formulaCode ∧
    content a (.inr 1)=naturalSection face NativeJointSpecificationCode.proofCode ∧
    JointStored a (.inr 0) (.inr 1)

theorem six_at (s : Input face I) (ρ : Nat → Scalar) : SixAt (sixPacket s ρ) :=
  ⟨five_at_of_cells _ _ (fun _ => rfl),rfl,rfl,
    (joint_stored_iff _ _ _ NativeJointSpecificationCode.proofCode rfl rfl).mpr
      NativeJointSpecificationCode.code_accepted⟩

theorem two_from_holds (h : Holds Nat (formula .nonzeroTwo)) : (1 : Scalar)+1≠0 := by
  obtain ⟨p,hp,hv⟩ := h
  have he : NativeJointElaboration.elaborateFormula [] (formula .nonzeroTwo)=
      some (.imp (.eq (.add .one .one) .zero) .falsity) := rfl
  rw [he] at hp
  cases hp
  exact hv

/-- Consequences of decoding the actual stored proof/formula pairs. -/
theorem six_laws {a : Input face (SixIndex I)} (h : SixAt a) :
    NativeCompletedPositiveConclusions.Anisotropy ∧ (1 : Scalar)+1≠0 ∧
    NativeCompletedPositiveConclusions.Halving ∧
    NativeCompletedInverseConclusions.InverseLaws ∧
    NativeCompletedInverseConclusions.UniqueInverse ∧
    ∀ L : Type, NativeJointGenericSentence.Sentence scalarOps L :=
  ⟨NativeCompletedPositiveConclusions.anisotropy_meaning.mp (five_at_holds h.1 .anisotropy Nat),
    two_from_holds (five_at_holds h.1 .nonzeroTwo Nat),
    NativeCompletedPositiveConclusions.halving_meaning.mp (five_at_holds h.1 .halving Nat),
    NativeCompletedInverseConclusions.inverse_meaning.mp (five_at_holds h.1 .inverse Nat),
    NativeCompletedInverseConclusions.unique_meaning.mp (five_at_holds h.1 .uniqueness Nat),
    joint_from_stored h.2.2.2⟩

theorem six_orbit (s : Input face I) (ρ : Nat → Scalar) (t : Nat) :
    orbit (sixPacket s ρ) t=sixPacket (orbit s t) ρ := by
  rw [sixPacket,packet_orbit,orbit_cells]
  rfl

def CarriesSix (f : Family (SixIndex I)) : Prop :=
  Specified _ f ∧ ∀ (face : Bool) (s : Input face I) (ρ : Nat → Scalar) (t : Nat),
    let a := orbit (sixPacket s ρ) t
    Event f a (successor a) ∧ SixAt a ∧ sourceView (sourceView a)=orbit s t ∧
    (∀ i, content a (.inl (.inl i))=content (orbit s t) i) ∧
    (∀ j, content a (.inr (j+2))=scalarSection face (ρ j))

theorem carries_six_iff (f : Family (SixIndex I)) :
    CarriesSix f ↔ Specified _ f := by
  constructor
  · exact fun h => h.1
  · intro hf
    refine ⟨hf,?_⟩
    intro sign s ρ t
    dsimp only
    rw [six_orbit]
    exact ⟨family_event _ hf _,six_at _ _,rfl,fun _ => rfl,fun _ => rfl⟩

theorem unique_family_carrying_six (I : Type) :
    ∃ f : Family (SixIndex I), CarriesSix f ∧ ∀ g, CarriesSix g → g=f :=
  ⟨selected _,(carries_six_iff _).mpr (selected_specified _),
    fun g hg => specified_eq_selected g hg.1⟩

/-- Even without a supplied source, each sign has a single generated admitted
input whose entire history stores the six checked formulas simultaneously. -/
theorem six_exist (face : Bool) (I : Type) :
    ∃ a : Input face (SixIndex I), ∀ t, SixAt (orbit a t) ∧
      Event (selected _) (orbit a t) (orbit a (t+1)) := by
  let s := seed face I
  let ρ : Nat → Scalar := fun _ => 0
  refine ⟨sixPacket s ρ,fun t => ?_⟩
  have h := ((carries_six_iff _).mpr (selected_specified (SixIndex I))).2 face s ρ t
  exact ⟨h.2.1,h.1⟩

end Concise.NativeSignedMembership
