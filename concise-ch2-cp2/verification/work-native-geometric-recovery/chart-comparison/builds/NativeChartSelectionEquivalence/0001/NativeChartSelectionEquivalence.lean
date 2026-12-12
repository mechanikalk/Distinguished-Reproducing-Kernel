import NativeChartEventTransport

/-! The original and the native admission predicates coincide for each fixed
ordered pair in every dimension. Existence of an admitted predecessor, the
complete state, and both scalar constraints are transported together. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace Concise.NativeChartComparison
open NativeSelection (Vec)
open Drk.FPL.CommutatorSelection (tangentGenerator)
variable {m : Nat}

def OriginalAdmits (face : Bool) (u v : ChartAdmission.Coordinate m) : Prop :=
  ∃ (S : Type) (L : S → ChartAdmission.ChartKernel face m) (extra : S → Prop)
    (next : S → S) (D : (ChartAdmission.proposal face m u v L extra next).AdmittedDomain),
      ∃ s, D.admitted s

def OriginalSelected (face : Bool) (u v : ChartAdmission.Coordinate m) : Prop :=
  (∑ i, Complex.normSq (u i)) = 1 ∧ (tangentGenerator u v).trace = 0 ∧
    OriginalAdmits face u v

theorem admission_readout_iff (face : Bool) (u v : Vec m) :
    NativeSelection.Admits face u v ↔ OriginalAdmits face (readVec u) (readVec v) := by
  constructor
  · rintro ⟨S,K,extra,next,D,s,hs⟩
    let L : S → ChartAdmission.ChartKernel face m := fun p => readKernel (K p)
    have h : ∀ p, Agrees (K p) (L p) := fun p => agrees_read (K p)
    exact ⟨S,L,extra,next,originalDomain h D,s,hs⟩
  · rintro ⟨S,L,extra,next,D,s,hs⟩
    let K : S → NativeSelection.ChartKernel face m := fun p => liftKernel (L p)
    have h : ∀ p, Agrees (K p) (L p) := fun p => agrees_lift (L p)
    exact ⟨S,K,extra,next,nativeDomain u v h D,s,hs⟩

theorem selected_readout_iff (face : Bool) (u v : Vec m) :
    NativeSelection.Selected face u v ↔ OriginalSelected face (readVec u) (readVec v) := by
  unfold NativeSelection.Selected OriginalSelected
  rw [unit_iff,trace_iff,admission_readout_iff]

theorem selected_lift_iff (face : Bool) (u v : ChartAdmission.Coordinate m) :
    NativeSelection.Selected face (liftVec u) (liftVec v) ↔ OriginalSelected face u v := by
  rw [selected_readout_iff,read_lift,read_lift]

theorem original_admission_equations (face : Bool) (u v : ChartAdmission.Coordinate m) :
    OriginalAdmits face u v ↔ NativeSelection.MapsChart face (liftVec u) (liftVec v) ∧
      NativeSelection.Returns face (liftVec u) (liftVec v) := by
  rw [← NativeSelection.admits_iff,admission_readout_iff,read_lift,read_lift]

/-- The original existential admission theorem obtained through native
selection while retaining the exact dimension, sign and original type of state. -/
theorem original_chart_admission_iff (face : Bool) (m : Nat) :
    (∃ (S : Type) (u v : ChartAdmission.Coordinate m)
      (L : S → ChartAdmission.ChartKernel face m) (extra : S → Prop)
      (next : S → S) (D : (ChartAdmission.proposal face m u v L extra next).AdmittedDomain),
      (∑ i, Complex.normSq (u i)) = 1 ∧ (tangentGenerator u v).trace = 0 ∧
        ∃ s, D.admitted s) ↔ m = 2 := by
  rw [← NativeSelection.admission_iff_two face m]
  constructor
  · rintro ⟨S,u,v,L,extra,next,D,hu,ht,s,hs⟩
    exact ⟨liftVec u,liftVec v,(selected_lift_iff face u v).mpr
      ⟨hu,ht,S,L,extra,next,D,s,hs⟩⟩
  · rintro ⟨u,v,h⟩
    obtain ⟨hu,ht,S,L,extra,next,D,s,hs⟩ := (selected_readout_iff face u v).mp h
    exact ⟨S,readVec u,readVec v,L,extra,next,D,hu,ht,s,hs⟩

/-- For every actual original selected pair, the corresponding constructed
frame has one identifying phase. No preferred global phase is imposed. -/
theorem original_selected_identification {face : Bool} {u v : ChartAdmission.Coordinate m}
    (h : OriginalSelected face u v) :
    ∃ e : m=2, ∃ d, NativeSelection.Identifies (e ▸ liftVec u) (e ▸ liftVec v) d ∧
      ∀ c, NativeSelection.Identifies (e ▸ liftVec u) (e ▸ liftVec v) c → c=d :=
  NativeSelection.selected_identification ((selected_lift_iff face u v).mpr h)

end Concise.NativeChartComparison
