import NativePolarIntercepts
import NativePolarCover

/-! Construct the chart and recover both marks. Even the normalization
of the second mark follows from the grid, zero strip and polarity. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Same Grid ChartMap)
open NativeCompletedScalarAlgebra NativeSelection
open NativeRelationSelection (orthogonal)
open NativeDirectUpdate (Fixed)
variable {X : Type} {Q : X → X → Prop} {e f : X} {s : Scalar → X}

/-- Use the actual grid relation as a correspondence. Its functionality,
injectivity and the reverse incidence implication are conclusions. -/
theorem AxisData.grid_relabel (h : AxisData Q e f s) (p : Pencils Q e f) (hb : ¬ Box Q) :
    ∃ r : Relabel (@orthogonal 2) Q,
      ∀ v x, Grid Q e f (s (v 0)) (s (v 1)) x ↔ x=r.send v := by
  apply polar_cover (fun v x => Grid Q e f (s (v 0)) (s (v 1)) x)
    (fun _ => h.make _ _) _ _ _ _ hb
  · intro x
    obtain ⟨a,b,hx⟩ := h.points p x
    exact ⟨vec a b,hx⟩
  · intro v w x hv hw
    have he := h.labels p hv hw
    exact vec_ext _ _ he.1 he.2
  · intro o ho
    have hz : o=s 0 := p.strip _ _ _ h.zero ho
    subst o
    exact ⟨fun x hx => h.zero x (p.reverse _ _ (h.radial _) hx),h.zero,
      fun z h' => p.strip _ _ _ h.zero h'⟩
  · intro v w x y hv hw he
    unfold orthogonal at he
    rw [overlap_two] at he
    exact h.lower p hv hw he

private theorem align_second (C : ChartMap Q) (he : C.E=e)
    (hg : ∀ a b x, Grid Q e f (C.axisPoint a) (C.axisPoint b) x ↔ x=C.xy a b) :
    C.F=f := by
  subst e
  have h := (hg 1 0 C.E).mpr rfl
  obtain ⟨d,w,hd,hw,hz,hf⟩ := h.2.2.2
  obtain ⟨a,b,rfl⟩ := C.exists_xy d
  obtain ⟨u,v,rfl⟩ := C.exists_xy w
  have ha : 1=a := (C.same_E 1 0 a b).mp hd.1
  have hu : 0=u := (C.same_E 0 0 u v).mp hz
  have hv : v=0 := by
    rw [C.radial] at hw
    grind only
  rw [← hu,hv] at hf
  have h₀ : Same Q C.E (C.axisPoint 0) f := by
    obtain ⟨c,t,rfl⟩ := C.exists_xy f
    apply (C.same_E 0 0 c t).mpr
    by_cases hc : star c=0
    · exact star_zero.symm.trans ((congrArg star hc.symm).trans (star_involutive c))
    have hq := (C.same 1 0 0 0 c t (.inl hc)).mp hf
    exact False.elim (hc (by grind only))
  symm
  apply (hg 0 1 f).mp
  exact ⟨C.on_axis _,C.on_axis _,h₀,_,_,hd,.inl rfl,hd.1,hd.2⟩

theorem AxisData.reconstruct (h : AxisData Q e f s) (p : Pencils Q e f) (hb : ¬ Box Q) :
    ∃ C : ChartMap Q, C.E=e ∧ C.F=f ∧ ∀ a, C.axisPoint a=s a := by
  obtain ⟨r,hr⟩ := h.grid_relabel p hb
  let C : ChartMap Q := {
    atPoint := r.send
    onto := fun x => by
      obtain ⟨v,rfl⟩ := r.onto x
      exact ⟨v 0,v 1,congrArg r.send (vec_ext _ _ rfl rfl)⟩
    inj := r.inj
    incidence := fun x y => (r.respects _ _).symm }
  have hs (a : Scalar) : C.axisPoint a=s a := ((hr (vec a 0) _).mp (h.axis p a)).symm
  have he : C.E=e := (hs 1).trans h.one
  refine ⟨C,he,align_second C he ?_,hs⟩
  intro a b x
  rw [hs,hs]
  exact hr (vec a b) x

def LocalPlane (Q : X → X → Prop) :=
  ∃ e f, Pencils Q e f ∧ ∃ s, AxisData Q e f s

theorem local_of_frame (l : Relabel (@orthogonal 2) Q) (hf : Frame Q e f) :
    Pencils Q e f ∧ ∃ s, AxisData Q e f s := by
  obtain ⟨C,rfl,rfl⟩ := chart_of_frame l hf
  exact ⟨chart_pencils C,_,chart_axisData C⟩

theorem local_relabel (p : LocalPlane Q) (hb : ¬ Box Q) :
    Nonempty (Relabel (@orthogonal 2) Q) := by
  obtain ⟨_,_,hp,_,h⟩ := p
  exact ⟨(h.grid_relabel hp hb).choose⟩

theorem local_iff (Q : X → X → Prop) :
    (LocalPlane Q ∧ (∃ b, Fixed b ∧ ReadsShape Q b)) ↔ Nonempty (Relabel (@orthogonal 2) Q) := by
  constructor
  · exact fun h => local_relabel h.1 ((unmarked _).mp h.2).2
  · rintro ⟨l⟩
    obtain ⟨e,f,hf,_⟩ := l.witness.mp witness_two
    exact ⟨⟨e,f,local_of_frame l hf⟩,(size_of_shape l).mpr rfl⟩

#print axioms AxisData.grid_relabel
#print axioms AxisData.reconstruct
#print axioms local_iff
end Concise.NativeIncidenceDiagram
