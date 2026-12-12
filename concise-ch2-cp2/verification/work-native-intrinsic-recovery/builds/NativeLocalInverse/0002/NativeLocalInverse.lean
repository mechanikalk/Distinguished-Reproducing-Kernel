import NativeLocalSpan

/-! Division on the marked radial by projection. There is no
completed scalar, choice of coordinates or sequence test here. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram.PencilMoves
open NativeIncidencePlane (Origin Radial Grid Plus Times Inverse Opposite)
variable {X : Type} {Q : X → X → Prop} {e f i x y z u v o a b c d : X}
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)

private theorem flip {x y : X} (h : Radial Q x y) : Radial Q y x :=
  h.elim (fun he => .inl he.symm) (fun n => .inr (fun ⟨z,h₁,h₂⟩ => n ⟨z,h₂,h₁⟩))

include p r pr

theorem product_exists (hx : Radial Q e x) (hy : Radial Q e y) :
    ∃ z, Times Q e f x y z := by
  obtain ⟨w,hw⟩ := p.make e y (.inl rfl) hy
  obtain ⟨v,z,hv,hr,_⟩ := pr _ _ _ _ hw (fun h => p.unit_from_reflection r h.1) hx
  exact ⟨z,v,w,hv,hw,flip hr⟩

omit r in
theorem divide (hx : Radial Q e x) (hn : ¬ Origin Q x) (hz : Radial Q e z) :
    ∃ y, Radial Q e y ∧ Times Q e f x y z ∧
      ∀ w, Times Q e f x w z → w=y := by
  obtain ⟨w,hw⟩ := p.make x z hx hz
  obtain ⟨v,y,hv,hr,eq⟩ := pr _ _ _ _ hw (fun h => hn h.1) (.inl rfl)
  refine ⟨y,hv.2.1,⟨w,v,hw,hv,hr⟩,?_⟩
  rintro t ⟨w',v',hw',hv',hr'⟩
  exact eq _ _ _ hw' hv' hr'

omit pr in
theorem times_one (hx : Radial Q e x) : Times Q e f x e x := by
  obtain ⟨o,ho⟩ := r.origin
  have zero : Times Q e f x o o :=
    ⟨x,e,p.on_axis hx ho,p.on_axis (.inl rfl) ho,hx⟩
  exact p.transport_ray ho (p.commute ho (p.plus_zero (.inl rfl) ho)) (p.plus_zero hx ho) zero

theorem factors_nonzero (h : Times Q e f x y z) (hn : ¬ Origin Q z) :
    ¬ Origin Q x ∧ ¬ Origin Q y := by
  have g := p.full_rays r pr
  obtain ⟨w,v,hw,hv,hr⟩ := h
  have h' : Times Q e f x y z := ⟨w,v,hw,hv,hr⟩
  constructor
  · intro hx
    have t : Times Q e f x y x :=
      ⟨x,v,p.on_axis hw.1 hx,hv,zero_axis hx⟩
    exact hn ((g.single t h') ▸ hx)
  · intro hy
    have t : Times Q e f x y y :=
      ⟨x,e,p.on_axis hw.1 hy,p.on_axis (.inl rfl) hy,hw.1⟩
    exact hn ((g.single t h') ▸ hy)

theorem right_inverse (hx : Radial Q e x) (hn : ¬ Origin Q x) :
    ∃ y, Radial Q e y ∧ ¬ Origin Q y ∧ Inverse Q e f x y ∧
      ∀ w, Inverse Q e f x w → w=y := by
  obtain ⟨y,hy,t,unique⟩ := p.divide pr hx hn (.inl rfl)
  exact ⟨y,hy,(p.factors_nonzero r pr t (p.unit_from_reflection r)).2,t,unique⟩

#print axioms product_exists
#print axioms divide
#print axioms times_one
#print axioms factors_nonzero
#print axioms right_inverse
end Concise.NativeIncidenceDiagram.PencilMoves
