import NativeSignedMembershipPacket
import NativePositiveCodecs
import NativeCompletedCheckerSoundness

/-! An exact checked-packet interface on native generated admitted inputs.
The two section headers must supply decoded numerals, an accepted proof tree
and the native interpretation. Membership quantifies over all return steps
of a specified signed family. -/
noncomputable section
set_option genInjectivity false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace Concise.NativeSignedMembership
open NativeCompletedPointGeometry (Scalar)
open NativeCompletedDatumBridge (scalarOps)
open NativeJointSigned NativeJointSyntax NativeJointCodecs NativeJointExtendedCodecs
open NativePositiveCodecs (checkCode codec)
open NativePositiveCore (extendedInfer)
variable {I J : Type} {face : Bool}

def Holds (J : Type) (p : Formula) : Prop :=
  NativeJointTypedMeaning.RawHolds (Index := J) scalarOps .nil p

def Stored (s : Input face J) (i j : J) : Prop :=
  ∃ n q p d, content s i=naturalSection face n ∧ content s j=naturalSection face q ∧
    decodeFormula n=some p ∧ decodeProof codec q=some d ∧
    NativeJointBooleanChecker.check extendedInfer d p=true ∧ Holds J p

theorem accepted_decodes (J : Type) (q : Nat) (p : Formula)
    (h : checkCode q (encodeFormula p)=true) :
    ∃ d, decodeProof codec q=some d ∧
      NativeJointBooleanChecker.check extendedInfer d p=true ∧ Holds J p := by
  obtain ⟨d,r,hd,hr,hc⟩ := NativeJointBooleanProofCodecs.rawCheck_decoded
    codec extendedInfer q (encodeFormula p) h
  rw [decodeFormula_encode] at hr
  cases Option.some.inj hr
  exact ⟨d,hd,hc,NativeJointBooleanChecker.check_sound scalarOps
    (NativeCompletedCheckerSoundness.rules_sound J) d p hc⟩

theorem stored_iff (s : Input face J) (i j : J) (q : Nat) (p : Formula)
    (hi : content s i=naturalSection face (encodeFormula p))
    (hj : content s j=naturalSection face q) :
    Stored s i j ↔ checkCode q (encodeFormula p)=true := by
  constructor
  · rintro ⟨n,r,g,d,hn,hr,hg,hd,hc,_⟩
    have hn' := natural_injective (hi.symm.trans hn)
    have hr' := natural_injective (hj.symm.trans hr)
    subst n
    subst r
    unfold checkCode NativeJointBooleanProofCodecs.rawCheck
    rw [hd,hg]
    exact hc
  · intro h
    obtain ⟨d,hd,hc,hv⟩ := accepted_decodes J q p h
    exact ⟨encodeFormula p,q,p,d,hi,hj,decodeFormula_encode p,hd,hc,hv⟩

def Event (f : Family J) (s t : Input face J) : Prop :=
  f.2 face s=t.val ∧ NativeJointGenericSentence.Relation scalarOps face s.val (f.1 face,t.val)

theorem family_event (f : Family J) (hf : Specified J f) (s : Input face J) :
    Event f s (successor s) := by
  rw [specified_eq_selected f hf]
  exact ⟨rfl,(selected_specified J face).2 s⟩

def Member (f : Family (I ⊕ Nat)) (s : Input face I) (ρ : Nat → Scalar)
    (q : Nat) (p : Formula) : Prop :=
  Specified (I ⊕ Nat) f ∧ ∀ t,
    let a := orbit (packet s ρ q (encodeFormula p)) t
    Event f a (successor a) ∧ Stored a (.inr 0) (.inr 1)

theorem member_iff (f : Family (I ⊕ Nat)) (s : Input face I) (ρ : Nat → Scalar)
    (q : Nat) (p : Formula) :
    Member f s ρ q p ↔ Specified (I ⊕ Nat) f ∧ checkCode q (encodeFormula p)=true := by
  constructor
  · rintro ⟨hf,ht⟩
    exact ⟨hf,(stored_iff (packet s ρ q (encodeFormula p)) (.inr 0) (.inr 1)
      q p rfl rfl).mp (ht 0).2⟩
  · rintro ⟨hf,hc⟩
    refine ⟨hf,fun t => ⟨family_event f hf _,?_⟩⟩
    rw [packet_orbit]
    exact (stored_iff _ _ _ q p rfl rfl).mpr hc

theorem member_holds {f : Family (I ⊕ Nat)} {s : Input face I} {ρ : Nat → Scalar}
    {q : Nat} {p : Formula} (h : Member f s ρ q p) (J : Type) : Holds J p := by
  obtain ⟨_,_,_,hv⟩ := accepted_decodes J q p ((member_iff _ _ _ _ _).mp h).2
  exact hv

theorem member_at {f : Family (I ⊕ Nat)} {s : Input face I} {ρ : Nat → Scalar}
    {q : Nat} {p : Formula} (h : Member f s ρ q p) (t : Nat) :
    Member f (orbit s t) ρ q p :=
  (member_iff _ _ _ _ _).mpr ((member_iff _ _ _ _ _).mp h)

theorem member_history {f : Family (I ⊕ Nat)} {s : Input face I} {ρ : Nat → Scalar}
    {q : Nat} {p : Formula} (h : Member f s ρ q p) (t : Nat) :
    let a := orbit (packet s ρ q (encodeFormula p)) t
    sourceView a=orbit s t ∧ Event f a (successor a) ∧ Stored a (.inr 0) (.inr 1) ∧
    (∀ i, content a (.inl i)=content (orbit s t) i) ∧
    content a (.inr 0)=naturalSection face (encodeFormula p) ∧
    content a (.inr 1)=naturalSection face q ∧
    (∀ j, content a (.inr (j+2))=scalarSection face (ρ j)) := by
  have hr := packet_readout s ρ q (encodeFormula p) t
  exact ⟨hr.1,(h.2 t).1,(h.2 t).2,hr.2⟩

end Concise.NativeSignedMembership
