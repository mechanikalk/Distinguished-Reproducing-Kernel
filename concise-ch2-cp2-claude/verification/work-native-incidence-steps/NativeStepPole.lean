import NativeStepPoleRecovery

/-! Two observations need agree on the presence of just one edge.
Testing only moves to the axes and noncollapsed chords then recovers
both complete readouts and the entire shared incidence relation. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap)
open NativeCompletedScalarAlgebra (star_one star_zero)
open NativeRelationSelection (orthogonal)
variable {X : Type} {Q : X → X → Prop} {e f : X} {s : Bool} {k j : X → X → X}

def OpenReadout (Q : X → X → Prop) (e f : X) (s : Bool) (k : X → X → X) :=
  AxialSlides Q e f k ∧ OpenChords Q e f s k

def SharedEdge (k j : X → X → X) := ∃ x y, Incidence k x y ∧ Incidence j x y

def JointSecants (Q : X → X → Prop) (e f : X) (k j : X → X → X) :=
  SharedEdge k j ∧ ∃ a g s t, Turn Q e f e a ∧ Turn Q e f f g ∧
    OpenReadout Q e f s k ∧ OpenReadout Q a g t j

theorem SecantReadout.incidence (l : Relabel (@orthogonal 2) Q) (hf : Frame Q e f)
    (h : SecantReadout Q e f s k) : Incidence k=Q := by
  obtain ⟨v,hv⟩ := readout_of_frame l hf s
  have hu := (secant_readout_iff l hf _ _).mp h
  have he : k=v := funext fun x => funext fun y => (hv.1 x y _).mp (hu x y)
  exact he.symm ▸ (blind l hf hv).2.1

theorem SecantReadout.openReadout (C : ChartMap Q) (h : SecantReadout Q C.E C.F s k) :
    OpenReadout Q C.E C.F s k :=
  ⟨(axial_slides_iff C).mpr h.1,h.2.open_chords C⟩

theorem OpenReadout.complete (C : ChartMap Q) (h : OpenReadout Q C.E C.F s k) {x y : X}
    (hi : Incidence k x y) : SecantReadout Q C.E C.F s k :=
  ⟨h.1.full C,h.2.complete C h.1 hi⟩

theorem joint_secants_iff (C : ChartMap Q) (k j : X → X → X) :
    JointSecants Q C.E C.F k j ↔ Secants Q C.E C.F k j := by
  have l := asRelabel C
  have hf := chart_frame C
  constructor
  · rintro ⟨⟨x,y,hx,hy⟩,a,g,s,t,ha,hg,hk,hj⟩
    obtain ⟨D,rfl,rfl⟩ := chart_of_frame l (moved_frame l hf ha hg)
    exact ⟨_,_,s,t,ha,hg,hk.complete C hx,hj.complete D hy⟩
  · rintro ⟨a,g,s,t,ha,hg,hk,hj⟩
    have hv := moved_frame l hf ha hg
    have hs : SharedEdge k j := by
      unfold SharedEdge
      rw [hk.incidence l hf,hj.incidence l hv]
      have he : Q (C.xy (-1) 0) (C.xy 1 0) := by
        rw [C.incident,star_one,star_zero]
        grind only
      exact ⟨_,_,he,he⟩
    obtain ⟨D,rfl,rfl⟩ := chart_of_frame l hv
    exact ⟨hs,_,_,s,t,ha,hg,hk.openReadout C,hj.openReadout D⟩

theorem JointSecants.incidence (C : ChartMap Q) (h : JointSecants Q C.E C.F k j) :
    Incidence k=Q ∧ Incidence j=Q := by
  obtain ⟨_,_,_,_,ha,hg,hk,hj⟩ := (joint_secants_iff C _ _).mp h
  have l := asRelabel C
  have hf := chart_frame C
  exact ⟨hk.incidence l hf,hj.incidence l (moved_frame l hf ha hg)⟩

#print axioms OpenReadout
#print axioms SharedEdge
#print axioms JointSecants
#print axioms SecantReadout.incidence
#print axioms OpenReadout.complete
#print axioms joint_secants_iff
#print axioms JointSecants.incidence
end Concise.NativeIncidenceDiagram
