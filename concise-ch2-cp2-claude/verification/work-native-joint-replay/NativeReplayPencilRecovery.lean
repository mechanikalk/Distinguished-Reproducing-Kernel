import NativeReplayPencilIntercepts

/-! Recover the complete marked chart using the weakened incidence
requirements. A grid entry has unique labels before rectangle exclusion.
Rectangle exclusion forces each label to have just one grid entry. -/
set_option genInjectivity false
set_option maxHeartbeats 2500000
namespace Concise.NativeIncidenceDiagram.LeanPencils
open NativeIncidencePlane (Same Grid ChartMap)
open NativeCompletedScalarAlgebra NativeSelection
open NativeRelationSelection (orthogonal)
variable {X : Type} {Q : X → X → Prop} {e f : X} {s : Scalar → X}
variable (p : LeanPencils Q e f) (h : AxisData Q e f s)
include p h

theorem inject {a b : Scalar} (he : s a=s b) : a=b := by
  have hp := h.add a (-a)
  rw [he,show (a+ -a : Scalar)=0 by grind only] at hp
  have hz := (h.zero_iff _).mp (p.zeroSum h _ _ _ _ h.zero hp (h.add b (-a)))
  grind only

private theorem same_axis {a b : Scalar} (he : Same Q e (s a) (s b)) : a=b := by
  have hg := p.axis h b
  have hk : Grid Q e f (s a) (s 0) (s b) :=
    ⟨h.radial _,hg.2.1,he,hg.2.2.2⟩
  exact p.inject h (p.strip _ _ _ h.zero hk).symm

theorem labels {a b c d : Scalar} {x : X}
    (hx : Grid Q e f (s a) (s b) x) (hy : Grid Q e f (s c) (s d) x) :
    a=c ∧ b=d := by
  refine ⟨p.same_axis h (fun w hw => (hx.2.2.1 w hw).trans (hy.2.2.1 w hw).symm),
    p.same_axis h ?_⟩
  obtain ⟨u,hu⟩ := h.make b a
  obtain ⟨v,hv⟩ := h.make d c
  intro w hw
  obtain ⟨t,rfl⟩ := h.spans _ hw
  obtain ⟨z,hz⟩ := h.make 0 t
  exact (p.vertical_probe hx hu h.zero (p.axis h t) hz).trans
    (p.vertical_probe hy hv h.zero (p.axis h t) hz).symm

theorem grid_relabel (hb : ¬ Box Q) : ∃ r : Relabel (@orthogonal 2) Q,
    ∀ v x, Grid Q e f (s (v 0)) (s (v 1)) x ↔ x=r.send v := by
  apply polar_cover (fun v x => Grid Q e f (s (v 0)) (s (v 1)) x)
    (fun _ => h.make _ _) _ _ _ _ hb
  · intro x
    obtain ⟨a,b,hx⟩ := p.cover x
    obtain ⟨u,rfl⟩ := h.spans _ hx.1
    obtain ⟨v,rfl⟩ := h.spans _ hx.2.1
    exact ⟨vec u v,hx⟩
  · intro v w x hv hw
    have he := p.labels h hv hw
    exact vec_ext _ _ he.1 he.2
  · intro o ho
    have hz : o=s 0 := p.strip _ _ _ h.zero ho
    subst o
    exact ⟨fun x hx => h.zero x (p.reverse _ _ (h.radial _) hx),h.zero,
      fun z h' => p.strip _ _ _ h.zero h'⟩
  · intro v w x y hv hw he
    unfold orthogonal at he
    rw [overlap_two] at he
    exact p.lower h hv hw he

/-- The second mark follows from the zero strip and the corner witness
of the first mark. No independent normalization of that mark is needed. -/
theorem chart (hb : ¬ Box Q) :
    ∃ C : ChartMap Q, C.E=e ∧ C.F=f ∧ ∀ a, C.axisPoint a=s a := by
  obtain ⟨r,hr⟩ := p.grid_relabel h hb
  let C : ChartMap Q := {
    atPoint := r.send
    onto := fun x => by
      obtain ⟨v,rfl⟩ := r.onto x
      exact ⟨v 0,v 1,congrArg r.send (vec_ext _ _ rfl rfl)⟩
    inj := r.inj
    incidence := fun x y => (r.respects _ _).symm }
  have hs (a : Scalar) : C.axisPoint a=s a := ((hr (vec a 0) _).mp (p.axis h a)).symm
  have he : C.E=e := (hs 1).trans h.one
  refine ⟨C,he,?_,hs⟩
  subst e
  have hg : Grid Q C.E f C.E (C.axisPoint 0) C.E := by
    have h₁ := p.axis h 1
    rw [h.one,← hs] at h₁
    exact h₁
  obtain ⟨d,w,hd,hw,hz,hf⟩ := hg.2.2.2
  obtain ⟨a,b,rfl⟩ := C.exists_xy d
  obtain ⟨u,v,rfl⟩ := C.exists_xy w
  have ha : 1=a := (C.same_E 1 0 a b).mp hd.1
  have hu : 0=u := (C.same_E 0 0 u v).mp hz
  have hv : v=0 := by rw [C.radial] at hw; grind only
  rw [← hu,hv] at hf
  have hz' : Same Q C.E (C.axisPoint 0) f := by
    obtain ⟨c,t,rfl⟩ := C.exists_xy f
    apply (C.same_E 0 0 c t).mpr
    by_cases hc : star c=0
    · exact star_zero.symm.trans ((congrArg star hc.symm).trans (star_involutive c))
    have hq := (C.same 1 0 0 0 c t (.inl hc)).mp hf
    exact False.elim (hc (by grind only))
  have hf' : Grid Q C.E f (C.axisPoint 0) (C.axisPoint 1) f :=
    ⟨C.on_axis _,C.on_axis _,hz',_,_,hd,.inl rfl,hd.1,hd.2⟩
  rw [hs,hs] at hf'
  exact ((hr (vec 0 1) f).mp hf').symm

theorem pencils (hb : ¬ Box Q) : Pencils Q e f := by
  obtain ⟨C,rfl,rfl,_⟩ := p.chart h hb
  exact chart_pencils C

#print axioms inject
#print axioms labels
#print axioms grid_relabel
#print axioms chart
#print axioms pencils
end Concise.NativeIncidenceDiagram.LeanPencils
