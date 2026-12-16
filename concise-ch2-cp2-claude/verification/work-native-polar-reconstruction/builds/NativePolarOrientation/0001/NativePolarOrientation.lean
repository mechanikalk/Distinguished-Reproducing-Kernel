import NativePolarRecognition

/-! Each ordered frame has exactly two possible imaginary marks.
Fixing either mark determines the entire chart pointwise. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram
open NativeCompletedScalarAlgebra (star star_zero)
open NativeCauchyScalars (imag)
open NativeIncidencePlane (ChartMap)
open NativeSelection (vec vec_ext Vec)
open NativeRelationSelection (orthogonal)
variable {X : Type} {Q : X → X → Prop}

theorem opposite_orientation (C : ChartMap Q) :
    C.axisPoint imag≠C.axisPoint (star imag) ∧ Calibrates Q C.E C.F (C.axisPoint (star imag)) := by
  obtain ⟨r,s,_,_,he,hf,hr,hs,hn,_⟩ := two_marked_relabels C C
  have ha : r.send (C.axisPoint imag)=C.axisPoint imag := hr imag 0
  have hb : s.send (C.axisPoint imag)=C.axisPoint (star imag) := by
    change s.send (C.xy imag 0)=C.xy (star imag) 0
    rw [hs,star_zero]
  rw [ha,hb] at hn
  let D : ChartMap Q := {
    atPoint := fun v => s.send (C.atPoint v)
    onto := fun y => by
      obtain ⟨x,rfl⟩ := s.onto y
      obtain ⟨a,b,rfl⟩ := C.onto x
      exact ⟨a,b,rfl⟩
    inj := fun h => C.inj (s.inj h)
    incidence := fun x y => (s.respects _ _).symm.trans (C.incidence x y) }
  have h := chart_calibrates D
  change Calibrates Q (s.send C.E) (s.send C.F) (s.send (C.axisPoint imag)) at h
  rw [he,hf,hb] at h
  exact ⟨hn,h⟩

theorem orientations_in_chart (C : ChartMap Q) (i : X) :
    Calibrates Q C.E C.F i ↔ i=C.axisPoint imag ∨ i=C.axisPoint (star imag) := by
  constructor
  · intro h
    obtain ⟨D,he,hf,hi,_⟩ := h.chart (asRelabel C).polarLimits.noBox
    rw [← hi]
    rcases (identityRelabel Q).rigid D C he hf with ha|ha
    · exact .inl (ha imag 0)
    · right
      exact (ha imag 0).trans (congrArg (C.xy (star imag)) star_zero)
  · rintro (rfl|rfl)
    · exact chart_calibrates C
    · exact (opposite_orientation C).2

theorem two_orientations (l : Relabel (@orthogonal 2) Q) {e f : X} (h : Frame Q e f) :
    ∃ i j, i≠j ∧ ∀ a, Calibrates Q e f a ↔ a=i ∨ a=j := by
  obtain ⟨C,rfl,rfl⟩ := chart_of_frame l h
  exact ⟨_,_,(opposite_orientation C).1,orientations_in_chart C⟩

theorem chart_unique_at_orientation (C D : ChartMap Q) (he : C.E=D.E) (hf : C.F=D.F)
    (hi : C.axisPoint imag=D.axisPoint imag) (v : Vec 2) : C.atPoint v=D.atPoint v := by
  rcases (identityRelabel Q).rigid C D he hf with ha|ha
  · have hv : vec (v 0) (v 1)=v := vec_ext _ _ rfl rfl
    exact (congrArg C.atPoint hv).symm.trans ((ha _ _).trans (congrArg D.atPoint hv))
  · exact False.elim ((opposite_orientation D).1
      (hi.symm.trans ((ha imag 0).trans (congrArg (D.xy (star imag)) star_zero))))

#print axioms opposite_orientation
#print axioms orientations_in_chart
#print axioms two_orientations
#print axioms chart_unique_at_orientation
end Concise.NativeIncidenceDiagram
