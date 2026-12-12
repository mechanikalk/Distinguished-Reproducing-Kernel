import NativeSelectedAgreement
import NativeJointSignedHistory

/-! Exact agreement of complete histories, at every state and returned kernel.
The native uniqueness and period-four proofs are independent of this file. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace Concise.NativeSelectedHistory
open NativeSelectedSource NativeSelectedFamily NativeSelectedCoverage
open Drk.FPL.GlobalReturnSuccessor

abbrev HistoryData (face : Bool) (I : Type) := (ℕ → State face I) × (ℕ → Kernel)

def transport {face : Bool} {I : Type} (q : HistoryData face I) : NativeJointSigned.Trace I :=
  (fun n => toNative (q.1 n),fun n => toNativeKernel (q.2 n))

theorem history_iff {face : Bool} {I : Type} (s : Source face I) (q : HistoryData face I) :
    NativeJointSigned.History (nativeInput s) (transport q) ↔ Geometry.History s.val q := by
  constructor
  · intro h
    exact ⟨toNative_injective h.1,fun n =>
      (relation_iff_specification (q.1 n) (q.2 n,q.1 (n+1))).mp (h.2 n)⟩
  · intro h
    exact ⟨congrArg toNative h.1,fun n =>
      (relation_iff_specification (q.1 n) (q.2 n,q.1 (n+1))).mpr (h.2 n)⟩

theorem original_history_eq {face : Bool} {I : Type} (s : Source face I)
    (q : HistoryData face I) (h : Geometry.History s.val q) :
    transport q=NativeJointSigned.history (nativeInput s) :=
  NativeJointSigned.history_eq _ _ ((history_iff s q).mpr h)

/-- Every native history has exactly one corresponding original specified
history. Both starting states are linked by the admitted-state equivalence. -/
theorem native_history_iff {face : Bool} {I : Type} (t : NativeJointSigned.Input face I)
    (r : NativeJointSigned.Trace I) :
    NativeJointSigned.History t r ↔
      ∃! q : HistoryData face I, Geometry.History (originalInput t).val q ∧ transport q=r := by
  constructor
  · intro hr
    obtain ⟨q,hq,hu⟩ := (Geometry.solution I).property.history face
      (originalInput t).val (originalInput t).property
    refine ⟨q,⟨hq,?_⟩,fun p hp => hu p hp.1⟩
    rw [original_history_eq _ q hq,native_original]
    exact (NativeJointSigned.history_eq t r hr).symm
  · rintro ⟨q,⟨hq,he⟩,_⟩
    have h := (history_iff (originalInput t) q).mpr hq
    rwa [native_original,he] at h

end Concise.NativeSelectedHistory
