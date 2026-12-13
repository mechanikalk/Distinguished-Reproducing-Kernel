import NativePositiveFiniteAxis

/-! Signed readings close under the point operations. Successor
cancels one step of a negative mark, or extends a natural reading.
Both sign changes in a square cancel by distributivity. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
namespace Concise.NativeIncidenceDiagram.LocalBook.Three
open NativeIncidencePlane (Origin Radial Plus Times Conjugate Opposite Numeral)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z o a b c : X}

private theorem zero_prod (p : PencilMoves Q e f) (hx : Radial Q e x) (ho : Origin Q o) :
    Times Q e f x o o := ⟨_,_,p.on_axis hx ho,p.on_axis (.inl rfl) ho,hx⟩

variable (h : Three Q e f i)
include h

theorem signed_cases (hx : LiteralPoint Q e f x) :
    Origin Q x ∨ PositiveMark Q e f x ∨ ∃ y, PositiveMark Q e f y ∧ Opposite Q e f x y := by
  obtain ⟨l,hl⟩ := hx
  cases l with
  | ofNat n =>
    exact Nat.rec (motive := fun m => Numeral Q e f m x →
      Origin Q x ∨ PositiveMark Q e f x ∨ ∃ y, PositiveMark Q e f y ∧ Opposite Q e f x y)
      (fun ho => .inl ho) (fun k _ ha => .inr (.inl ⟨k,ha⟩)) n hl
  | negSucc n =>
    obtain ⟨a,ha,_,ho,k⟩ := hl
    exact .inr (.inr ⟨a,⟨n,ha⟩,_,ho,h.ground.2.moves.commute ho k⟩)

theorem signed_axis (hx : LiteralPoint Q e f x) : Radial Q e x := by
  rcases h.signed_cases hx with ho|m|⟨_,_,_,ho,op⟩
  · exact zero_axis ho
  · exact m.axis
  · exact ((h.ground.2.moves.vertical ho).mpr op).axes.1

theorem signed_fixed (hx : LiteralPoint Q e f x) : Conjugate Q e f x x := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,cx⟩ := p.conjugate_exists r (h.signed_axis hx)
  rcases h.signed_cases hx with ho|m|⟨a,ma,op⟩
  · exact h.point.finite.fixZero _ ho
  · exact h.mark_conj m
  · obtain ⟨_,ho,add⟩ := op
    have q := (p.conj_plus r cx (h.mark_conj ma) (h.point.finite.fixZero _ ho)).mp add
    exact p.cancel ho (p.commute ho q) (p.commute ho add) ▸ cx

private theorem negative_reading {n : Nat} (hx : Numeral Q e f n x) (op : Opposite Q e f x y) :
    LiteralPoint Q e f y := by
  refine Nat.rec (motive := fun k => Numeral Q e f k x → LiteralPoint Q e f y)
    ?_ (fun k _ ha => ⟨.negSucc k,x,ha,op⟩) n hx
  intro hz
  obtain ⟨_,ho,s⟩ := op
  obtain ⟨_,p,_,_,_⟩ := h.ground
  have ry := ((p.vertical ho).mpr s).axes.2.1
  exact ⟨.ofNat 0,p.single ho s (p.commute ho (p.plus_zero ry hz)) ▸ ho⟩

theorem signed_opp (hx : LiteralPoint Q e f x) (op : Opposite Q e f x y) :
    LiteralPoint Q e f y := by
  rcases h.signed_cases hx with ho|m|⟨_,ma,_,ho,s⟩
  · exact h.negative_reading (n:=0) ho op
  · obtain ⟨n,hn⟩ := m
    exact h.negative_reading hn op
  · obtain ⟨_,hz,t⟩ := op
    have p := h.ground.2.moves
    exact p.cancel ho s (p.zero_unique hz ho ▸ t) ▸ ma.literal

theorem signed_step (hx : LiteralPoint Q e f x) (s : Plus Q e f x e y) :
    LiteralPoint Q e f y := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨l,hl⟩ := hx
  cases l with
  | ofNat n => exact ⟨.ofNat n.succ,x,hl,s⟩
  | negSucc n =>
    obtain ⟨j,⟨u,hu,t⟩,o,ho,neg⟩ := hl
    obtain ⟨_,g⟩ := p.sum_exists ho (numeral_radial hu) s.1
    have eq := p.add_assoc r pr h.no_box t (p.commute ho s) neg g
    exact h.negative_reading hu ⟨o,ho,eq.symm ▸ g⟩

private theorem add_numeral {n : Nat} (hx : LiteralPoint Q e f x)
    (hy : Numeral Q e f n y) (s : Plus Q e f x y z) : LiteralPoint Q e f z := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  refine Nat.rec (motive := fun k => ∀ {u v}, Numeral Q e f k u → Plus Q e f x u v →
    LiteralPoint Q e f v) ?_ ?_ n hy s
  · intro u v hz t
    exact p.single ho (p.plus_zero (h.signed_axis hx) hz) t ▸ hx
  · intro m ih u v hu t
    obtain ⟨_,hn,step⟩ := hu
    obtain ⟨_,add⟩ := p.sum_exists ho (h.signed_axis hx) (numeral_radial hn)
    obtain ⟨_,next⟩ := p.sum_exists ho add.1 (.inl rfl)
    exact p.single ho (p.transport ho add step next) t ▸ h.signed_step (ih hn add) next

theorem signed_sum (hx : LiteralPoint Q e f x) (hy : LiteralPoint Q e f y)
    (s : Plus Q e f x y z) : LiteralPoint Q e f z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨l,hl⟩ := hy
  cases l with
  | ofNat n => exact h.add_numeral (n:=n) hx hl s
  | negSucc n =>
    obtain ⟨b,hb,o,ho,k⟩ := hl
    obtain ⟨a,ha⟩ := p.solve ho (h.signed_axis hx) (zero_axis ho)
    obtain ⟨_,t⟩ := p.sum_exists ho ((p.vertical ho).mpr ha).axes.2.1 (numeral_radial hb)
    have ax : Opposite Q e f a x := ⟨o,ho,p.commute ho ha⟩
    have by' : Opposite Q e f b y := ⟨o,ho,k⟩
    have u := h.add_numeral (h.signed_opp hx ⟨o,ho,ha⟩) hb t
    exact h.signed_opp u (p.opposite_sum r pr h.no_box t s ax by')

private theorem mul_numeral {n : Nat} (hx : LiteralPoint Q e f x)
    (hy : Numeral Q e f n y) (t : Times Q e f x y z) : LiteralPoint Q e f z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  have rx := h.signed_axis hx
  refine Nat.rec (motive := fun k => ∀ {u v}, Numeral Q e f k u → Times Q e f x u v →
    LiteralPoint Q e f v) ?_ ?_ n hy t
  · intro u v hz m
    exact ⟨.ofNat 0,(p.full_rays r pr).single (zero_prod p rx hz) m ▸ hz⟩
  · intro k ih u v hu m
    obtain ⟨_,hn,step⟩ := hu
    obtain ⟨_,prod⟩ := p.product_exists r pr rx (numeral_radial hn)
    exact h.signed_sum (ih hn prod) hx
      (p.left_dist r pr h.no_box step prod (p.times_one r rx) m)

theorem signed_product (hx : LiteralPoint Q e f x) (hy : LiteralPoint Q e f y)
    (t : Times Q e f x y z) : LiteralPoint Q e f z := by
  obtain ⟨l,hl⟩ := hy
  cases l with
  | ofNat n => exact h.mul_numeral (n:=n) hx hl t
  | negSucc n =>
    obtain ⟨_,p,r,pr,_⟩ := h.ground
    obtain ⟨b,hb,o,ho,op⟩ := hl
    have rx := h.signed_axis hx
    obtain ⟨_,prod⟩ := p.product_exists r pr rx (numeral_radial hb)
    exact h.signed_opp (h.mul_numeral hx hb prod)
      ⟨o,ho,p.left_dist r pr h.no_box op prod t (zero_prod p rx ho)⟩

theorem signed_square (hx : LiteralPoint Q e f x) (t : Times Q e f x x z) :
    Origin Q z ∨ PositiveMark Q e f z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  have rx := h.signed_axis hx
  rcases h.signed_cases hx with hz|m|⟨a,ma,_,ho,op⟩
  · exact .inl ((p.full_rays r pr).single (zero_prod p rx hz) t ▸ hz)
  · exact .inr (h.mark_product m m t)
  · obtain ⟨_,xa⟩ := p.product_exists r pr rx ma.axis
    obtain ⟨_,aa⟩ := p.product_exists r pr ma.axis ma.axis
    have l := p.left_dist r pr h.no_box op t xa (zero_prod p rx ho)
    have k := p.left_dist r pr h.no_box op (h.drawing_comm xa) aa (zero_prod p ma.axis ho)
    exact .inr (p.cancel ho k (p.commute ho l) ▸ h.mark_product ma ma aa)

#print axioms signed_cases
#print axioms signed_axis
#print axioms signed_fixed
#print axioms signed_opp
#print axioms signed_step
#print axioms signed_sum
#print axioms signed_product
#print axioms signed_square
end LocalBook.Three
end Concise.NativeIncidenceDiagram
