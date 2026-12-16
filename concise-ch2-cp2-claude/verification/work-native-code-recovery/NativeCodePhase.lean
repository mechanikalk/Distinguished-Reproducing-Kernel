import NativeCodePhaseAction

/-! The pairing-defined phase is additive, squares to the additive
opposite and has fourth power the identity on rows. At the unit there
is no earlier return, and the coordinate turn has a different row. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Conjugate Pairing AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z w u v a b c d o : X}

variable (h : Three Q e f i)
include h

theorem phase_add (sum : AddPoint Q e f x y z)
    (tx : PhaseTurn Q e f i x u) (ty : PhaseTurn Q e f i y v)
    (out : AddPoint Q e f u v w) : PhaseTurn Q e f i z w := by
  intro k a b za wb
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,xk⟩ := p.pairing_exists r t x k
  obtain ⟨_,yk⟩ := p.pairing_exists r t y k
  obtain ⟨_,uk⟩ := p.pairing_exists r t u k
  obtain ⟨_,vk⟩ := p.pairing_exists r t v k
  have src := p.gram_add r t h.no_box sum xk yk za
  have dst := p.gram_add r t h.no_box out uk vk wb
  obtain ⟨_,m⟩ := p.product_exists r t (term_axis h (t:=.imag) rfl) src.1
  exact p.single ho (p.left_dist r t h.no_box src (tx k _ _ xk uk) (ty k _ _ yk vk) m) dst ▸ m

theorem phase_additive : AdditiveSymmetry Q e f (PhaseTurn Q e f i) := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  refine ⟨phase_exists h,phase_onto h,?_,?_,phase_add h⟩
  · intro x y z ty tz
    obtain ⟨_,_,gy⟩ := p.grid.cover y
    obtain ⟨_,_,gz⟩ := p.grid.cover z
    obtain ⟨rfl,rfl⟩ := (p.row_labels r t h.no_box gy gz).mp ((phase_action h).unique h ty tz)
    exact p.grid_not_distinct r t h.no_box gy gz
  · exact fun nx ny => phase_respects h (fun z => (p.same_tests r t h.no_box nx z).1)
      (fun z => (p.same_tests r t h.no_box ny z).1)

theorem phase_square (ho : Origin Q o) (tx : PhaseTurn Q e f i x y)
    (ty : PhaseTurn Q e f i y z) : AddPoint Q e f x z o := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,neg,ii⟩ := h.square
  have twice {a b c} (ra : Radial Q e a) (m : Times Q e f i a b)
      (n : Times Q e f i b c) : Plus Q e f a c o := by
    obtain ⟨_,prod⟩ := p.product_exists r t (product_axis ii) ra
    have eq := p.mul_assoc r t h.no_box ii m prod n
    obtain ⟨_,hj,add⟩ := p.neg_one_mul r t h.no_box neg (eq ▸ prod)
    exact p.zero_unique hj ho ▸ add
  obtain ⟨_,_,gx⟩ := p.grid.cover x
  obtain ⟨_,_,gy⟩ := p.grid.cover y
  obtain ⟨_,_,gz⟩ := p.grid.cover z
  obtain ⟨m,n⟩ := phase_coordinates h tx gx gy
  obtain ⟨m',n'⟩ := phase_coordinates h ty gy gz
  exact ⟨_,_,_,_,_,_,gx,gz,twice gx.1 m m',twice gx.2.1 n n',p.on_axis (zero_axis ho) ho⟩

theorem phase_fourth (tx : PhaseTurn Q e f i x y) (ty : PhaseTurn Q e f i y z)
    (tz : PhaseTurn Q e f i z u) (tu : PhaseTurn Q e f i u v) : SameRow Q x v := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have nn := p.solve_not_distinct r t h.no_box (p.point_comm r (phase_square h ho tx ty))
    (phase_square h ho tz tu)
  exact fun w => (p.same_tests r t h.no_box nn w).1

theorem phase_not_two (turn : PhaseTurn Q e f i i x) : ¬ SameRow Q e x := by
  intro eq
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have back := phase_respects h (fun _ => Iff.rfl) (fun z => (eq z).symm) turn
  have ii := (phase_coordinates h back (p.on_axis (term_axis h (t:=.imag) rfl) ho)
    (p.on_axis (.inl rfl) ho)).1
  obtain ⟨_,⟨_,hz,add⟩,sq⟩ := h.square
  exact h.two_nonzero ((p.full_rays r t).single sq ii ▸ add) hz

theorem phase_order_four :
    ∃ y z, PhaseTurn Q e f i e i ∧ PhaseTurn Q e f i i y ∧
      PhaseTurn Q e f i y z ∧ PhaseTurn Q e f i z e ∧
      ¬ SameRow Q e i ∧ ¬ SameRow Q e y ∧ ¬ SameRow Q e z := by
  obtain ⟨y,ti⟩ := phase_exists h i
  obtain ⟨z,ty⟩ := phase_exists h y
  obtain ⟨_,tz⟩ := phase_exists h z
  have ret := phase_fourth h (phase_unit h) ti ty tz
  have last := phase_respects h (fun _ => Iff.rfl) (fun x => (ret x).symm) tz
  have one : ¬ SameRow Q e i := by
    intro eq
    have next := ((phase_action h).rows h (phase_unit h) ti).mp eq
    exact phase_not_two h ti (fun x => (eq x).trans (next x))
  exact ⟨_,_,phase_unit h,ti,ty,last,one,phase_not_two h ti,fun eq =>
    one (((phase_action h).rows h last (phase_unit h)).mp (fun x => (eq x).symm))⟩

theorem phase_distinct_turn (tx : Turn Q e f e x) : ¬ SameRow Q i x := by
  intro same
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,gx⟩ := p.turn_grid r (p.on_axis (.inl rfl) ho) tx
  have gi := p.on_axis (term_axis h (t:=.imag) rfl) ho
  have eq := ((p.row_labels r t h.no_box gi gx).mp same).1
  exact h.imag_nonzero (eq.symm ▸ ho)

#print axioms phase_add
#print axioms phase_additive
#print axioms phase_square
#print axioms phase_fourth
#print axioms phase_not_two
#print axioms phase_order_four
#print axioms phase_distinct_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile
