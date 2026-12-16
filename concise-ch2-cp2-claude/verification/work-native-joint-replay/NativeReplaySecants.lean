import NativeReplayPointTests
import NativeReplayOutputControl

/-! The observations are characterized by incidence slides and
one-dimensional secant tests in two consecutive frames. The two
signs and all marks must work together. -/
set_option genInjectivity false
set_option maxHeartbeats 2100000
namespace Concise.NativeIncidenceDiagram
open NativeRelationSelection (orthogonal)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

def Secants (Q : X → X → Prop) (e f : X) (k j : X → X → X) :=
  ∃ a g s t, Turn Q e f e a ∧ Turn Q e f f g ∧
    SecantReadout Q e f s k ∧ SecantReadout Q a g t j

def FromChords (k j : X → X → X) :=
  let Q := Incidence k
  ∃ e f i, Ground Q e f i ∧ Secants Q e f k j

theorem moved_frame (l : Relabel (@orthogonal 2) Q) (h : Frame Q e f)
    {a g : X} (ha : Turn Q e f e a) (hg : Turn Q e f f g) : Frame Q a g := by
  obtain ⟨r,hr⟩ := rotation_of_frame l h
  rw [(hr.1.2 _ _).mp ha,(hr.1.2 _ _).mp hg]
  exact (r.frame _ _).mp h

theorem from_chords_iff (k j : X → X → X) : FromChords k j ↔ Recognizes k j := by
  constructor
  · rintro ⟨e,f,i,h,a,g,s,t,ha,hg,hk,hj⟩
    have c := (ground_calibrates.mp h).2
    obtain ⟨C,rfl,rfl,_⟩ := h.chart
    have l := asRelabel C
    have hf := chart_frame C
    exact ⟨(size_of_shape l).mpr rfl,_,_,i,a,g,s,t,c,ha,hg,
      (secant_readout_iff l hf _ _).mp hk,
      (secant_readout_iff l (moved_frame l hf ha hg) _ _).mp hj⟩
  · rintro ⟨b,e,f,i,a,g,s,t,c,ha,hg,hk,hj⟩
    have h : Ground (Incidence k) e f i := ground_calibrates.mpr ⟨((unmarked _).mp b).2,c⟩
    obtain ⟨C,rfl,rfl,_⟩ := h.chart
    have l := asRelabel C
    have hf := chart_frame C
    exact ⟨_,_,_,h,a,g,s,t,ha,hg,(secant_readout_iff l hf _ _).mpr hk,
      (secant_readout_iff l (moved_frame l hf ha hg) _ _).mpr hj⟩

theorem from_chords_relation (Q : X → X → Prop) :
    AdmitsGround Q ↔ ∃ k j, FromChords k j ∧ Incidence k=Q := by
  simp only [from_chords_iff,admits_ground_iff,return_iff]

#print axioms FromChords
#print axioms from_chords_iff
#print axioms from_chords_relation
end Concise.NativeIncidenceDiagram
