import NativeStepPole

/-! Keep the entire first observation fixed. In the turned frame a
free replacement at the pole passes all the individual open tests.
It disables every incidence in the second observation exactly when
the replacement is not the origin. -/
set_option genInjectivity false
set_option maxHeartbeats 2300000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Origin)
open NativeCompletedScalarAlgebra (star_one star_zero)
variable {X : Type} {Q : X → X → Prop} {k : X → X → X} {s : Bool}

theorem OffPoleSecants.open_chords (C : ChartMap Q) (h : OffPoleSecants Q C.E C.F s k) :
    OpenChords Q C.E C.F s k := by
  intro x hx hn
  obtain ⟨a,rfl⟩ := (C.axis _).mp hx
  have hp := (polar_chord_iff C a _).mpr rfl
  have hu := (sample_at_iff C s a _).mpr rfl
  have hv := (sample_at_iff C s (mate a) _).mpr rfl
  have hd : C.axisPoint a≠C.axisPoint (mate a) :=
    fun he => hn ((chord_collapses C _).mp (he.symm ▸ hp))
  obtain ⟨ho,g,_⟩ := h _ _ _ _ hx hp hu hv hd
  exact ⟨_,_,_,hp,hu,hv,ho,.inl g⟩

theorem shared_edge_control (C : ChartMap Q) (s t : Bool) :
    ∃ k a g, SecantReadout Q C.E C.F s k ∧ Incidence k=Q ∧
      Turn Q C.E C.F C.E a ∧ Turn Q C.E C.F C.F g ∧
      ∀ v, ∃ j, OpenReadout Q a g t j ∧
        (∀ x y, Incidence j x y ↔ Origin Q v ∧ Q x y) ∧
        (SharedEdge k j ↔ Origin Q v) ∧ (Secants Q C.E C.F k j ↔ Origin Q v) := by
  have l := asRelabel C
  have hf := chart_frame C
  obtain ⟨k,hk⟩ := readout_of_frame l hf s
  have hr := (secant_readout_iff l hf s k).mpr (fun x y => (hk.1 _ _ _).mpr rfl)
  obtain ⟨r,h⟩ := rotation_of_frame l hf
  have ha := (h.1.2 C.E _).mpr rfl
  have hg := (h.1.2 C.F _).mpr rfl
  have hm := moved_frame l hf ha hg
  obtain ⟨D,he,hf'⟩ := chart_of_frame l hm
  rw [← he] at ha
  rw [← hf'] at hg
  refine ⟨k,D.E,D.F,hr,hr.incidence l hf,ha,hg,fun v => ?_⟩
  obtain ⟨j,hs,ho,_,hc⟩ := secant_pole_control D t v
  have hj : OpenReadout Q D.E D.F t j :=
    ⟨(axial_slides_iff D).mpr hs,ho.open_chords D⟩
  have eq (x y : X) : Incidence j x y ↔ Origin Q v ∧ Q x y := by
    have full : Origin Q v → Incidence j=Q :=
      fun hv => (hc.mpr hv).incidence (asRelabel D) (chart_frame D)
    constructor
    · intro hi
      have hv := hc.mp (hj.complete D hi)
      exact ⟨hv,full hv ▸ hi⟩
    · rintro ⟨hv,hi⟩
      rw [full hv]
      exact hi
  have sec : Secants Q C.E C.F k j ↔ Origin Q v := by
    constructor
    · intro hsec
      obtain ⟨⟨x,y,_,hxy⟩,_⟩ := (joint_secants_iff C k j).mpr hsec
      exact ((eq x y).mp hxy).1
    · exact fun hv => ⟨_,_,_,_,ha,hg,hr,hc.mpr hv⟩
  refine ⟨j,hj,eq,?_,sec⟩
  exact ⟨fun ⟨x,y,_,hxy⟩ => ((eq x y).mp hxy).1,
    fun hv => ((joint_secants_iff C k j).mpr (sec.mpr hv)).1⟩

#print axioms OffPoleSecants.open_chords
#print axioms shared_edge_control
end Concise.NativeIncidenceDiagram
