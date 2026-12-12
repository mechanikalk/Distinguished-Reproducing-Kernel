import NativeJointSignedTransport

/-! The complete native rule is reversible. Its period is exactly four, and
each initial input determines every raw state and returned kernel in its
history. Future admission and generation are consequences of the relation. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeJointSigned
open NativeCompletedPointGeometry
open NativeCompletedDatumBridge (scalarOps)
variable {I : Type} {face : Bool}

def previous (s : Input face I) : Input face I := successor (successor (successor s))

theorem successor_previous (s : Input face I) : successor (previous s)=s := successor_four s
theorem previous_successor (s : Input face I) : previous (successor s)=s := successor_four s

theorem previous_event (s : Input face I) :
    NativeJointGenericSentence.Relation scalarOps face (previous s).val (canonical face,s.val) := by
  rw [relation_iff,successor_previous]
  rfl

theorem unique_previous (s : Input face I) :
    ∃ p : Input face I, NativeJointGenericSentence.Relation scalarOps face p.val
      (canonical face,s.val) ∧ ∀ q : Input face I,
      NativeJointGenericSentence.Relation scalarOps face q.val (canonical face,s.val) → q=p := by
  refine ⟨previous s,previous_event s,?_⟩
  intro q hq
  have he : s=successor q := Subtype.ext (congrArg Prod.snd ((relation_iff q _).mp hq))
  rw [he,previous_successor]

theorem no_two_return (s : Input face I) : successor (successor s)≠s := by
  intro h
  have hc := congrArg direction h
  rw [direction_next,action_next,direction_next,action_square] at hc
  have h1 := congrArg Prod.fst hc
  have h2 := congrArg Prod.snd hc
  change -(direction s).1=(direction s).1 at h1
  change -(direction s).2=(direction s).2 at h2
  have hu := direction_unit s
  unfold pointNorm pairing at hu
  have hn : (2 : Scalar) ≠ 0 := NativeCauchyScalars.two_ne_zero
  grind only

theorem no_one_return (s : Input face I) : successor s≠s := by
  intro h
  exact no_two_return s ((congrArg successor h).trans h)

theorem no_three_return (s : Input face I) : previous s≠s := by
  intro h
  exact no_one_return s ((congrArg successor h).symm.trans (successor_previous s))

def orbit (s : Input face I) : Nat → Input face I
  | 0 => s
  | n+1 => successor (orbit s n)

theorem orbit_four (s : Input face I) (n : Nat) : orbit s (n+4)=orbit s n :=
  successor_four (orbit s n)

abbrev Trace (I : Type) := (Nat → NState I) × (Nat → NKernel)

def History (s : Input face I) (q : Trace I) : Prop :=
  q.1 0=s.val ∧ ∀ n, NativeJointGenericSentence.Relation scalarOps face
    (q.1 n) (q.2 n,q.1 (n+1))

def history (s : Input face I) : Trace I := (fun n => (orbit s n).val, fun _ => canonical face)

theorem history_valid (s : Input face I) : History s (history s) :=
  ⟨rfl,fun n => (relation_iff (orbit s n) _).mpr rfl⟩

theorem history_eq (s : Input face I) (q : Trace I) (h : History s q) : q=history s := by
  have states (n : Nat) : q.1 n=(orbit s n).val := by
    induction n with
    | zero => exact h.1
    | succ n ih =>
      have he := h.2 n
      rw [ih] at he
      exact congrArg Prod.snd ((relation_iff (orbit s n) _).mp he)
  exact Prod.ext (funext states) (funext (fun n => (exact_return (h.2 n)).1))

theorem exists_unique_history (s : Input face I) :
    ∃ q, History s q ∧ ∀ r, History s r → r=q :=
  ⟨history s,history_valid s,history_eq s⟩

theorem history_at (s : Input face I) (q : Trace I) (h : History s q) (n : Nat) :
    NativeJointGenericSentence.Generated scalarOps face (q.1 n) ∧
    NativeJointGenericSentence.Admitted scalarOps face (q.1 n) ∧
    q.2 n=canonical face ∧ q.1 (n+4)=q.1 n ∧
    q.1 (n+1)≠q.1 n ∧ q.1 (n+2)≠q.1 n ∧ q.1 (n+3)≠q.1 n := by
  rw [history_eq s q h]
  exact ⟨(orbit s n).property.1,(orbit s n).property.2,rfl,
    congrArg Subtype.val (orbit_four s n),
    fun he => no_one_return (orbit s n) (Subtype.ext he),
    fun he => no_two_return (orbit s n) (Subtype.ext he),
    fun he => no_three_return (orbit s n) (Subtype.ext he)⟩

end Concise.NativeJointSigned
