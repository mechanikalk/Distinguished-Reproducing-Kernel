import NativeBasisBase

/-! Positive marks and literal readings close under the operations
needed to draw a scaled integer comparison on the marked axis. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open Seed
open NativeIncidencePlane (Origin Radial Numeral Plus Times Difference Opposite Conjugate)
open PencilMoves (zero_axis product_axis)
open IntegerTerm (denominator)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y z a b c d j k u v w m t l r o : X}
variable {C D : GaussianCode} {n : Nat} {A B : IntegerTerm}
variable (h : Basic Q e f i)
include h

namespace Basic

theorem mark_sum (hx : PositiveMark Q e f x) (hy : PositiveMark Q e f y)
    (g : Plus Q e f x y z) : PositiveMark Q e f z := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨n,hn⟩ := hy
  refine Nat.rec (motive := fun m => ∀ {a b}, Numeral Q e f m a →
    Plus Q e f x a b → PositiveMark Q e f b) ?_ ?_ n.succ hn g
  · intro a b hz u
    exact p.single ho (p.plus_zero hx.axis hz) u ▸ hx
  · intro m ih a b ha u
    obtain ⟨j,hj,s⟩ := ha
    obtain ⟨_,t⟩ := p.sum_exists ho hx.axis (numeral_radial hj)
    obtain ⟨_,v⟩ := p.sum_exists ho t.1 (.inl rfl)
    exact p.single ho (p.transport ho t s v) u ▸ (ih hj t).step v

omit h in
private theorem previous_mark {m : Nat} (ha : Numeral Q e f m.succ x) :
    ∃ v, Numeral Q e f m v ∧ Plus Q e f v e x := ha

theorem mark_product (hx : PositiveMark Q e f x) (hy : PositiveMark Q e f y)
    (g : Times Q e f x y z) : PositiveMark Q e f z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨n,hn⟩ := hy
  refine Nat.rec (motive := fun m => ∀ {a b}, Numeral Q e f m.succ a →
    Times Q e f x a b → PositiveMark Q e f b) ?_ ?_ n hn g
  · intro a b ha u
    obtain ⟨o,ho',k⟩ := ha
    obtain rfl := p.single ho (p.commute ho (p.plus_zero (.inl rfl) ho')) k
    exact (p.full_rays r s).single (p.times_one r hx.axis) u ▸ hx
  · intro m ih a b ha u
    obtain ⟨j,hj,k⟩ := previous_mark (m:=m.succ) ha
    obtain ⟨_,t⟩ := p.product_exists r s hx.axis (numeral_radial hj)
    exact h.mark_sum (ih hj t) hx (p.left_dist r s h.no_box k t (p.times_one r hx.axis) u)

theorem mark_conj (hx : PositiveMark Q e f x) : Conjugate Q e f x x :=
  h.panel.mark_fixed ((h.positive_mark_iff _).mpr hx).1

theorem zero_fixed (ho : Origin Q o) : Conjugate Q e f o o :=
  h.panel.mark_fixed (.zero ho)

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
    exact .inr (.inr ⟨a,⟨n,ha⟩,_,ho,h.panel.moves.commute ho k⟩)

theorem signed_fixed (hx : LiteralPoint Q e f x) : Conjugate Q e f x x := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,cx⟩ := p.conjugate_exists r (h.signed_axis hx)
  rcases h.signed_cases hx with ho|m|⟨a,ma,op⟩
  · exact h.zero_fixed ho
  · exact h.mark_conj m
  · obtain ⟨_,ho,add⟩ := op
    have q := (p.conj_plus r cx (h.mark_conj ma) (h.zero_fixed ho)).mp add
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
    have p := h.panel.moves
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
    exact ⟨.ofNat 0,(p.full_rays r pr).single (h.times_zero rx hz) m ▸ hz⟩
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
      ⟨o,ho,p.left_dist r pr h.no_box op prod t (h.times_zero rx ho)⟩

theorem int_literal (g : IntegerTerm.Draw Q e f A x) : LiteralPoint Q e f x := by
  induction A generalizing x with
  | nat n => exact ⟨.ofNat n,g⟩
  | lit j => exact ⟨j,g⟩
  | one =>
    change x=e at g
    exact g.symm ▸ h.positive_unit.literal
  | neg _ ih =>
    obtain ⟨_,d,op⟩ := g
    exact h.signed_opp (ih d) op
  | add _ _ ih jh =>
    obtain ⟨_,u,_,v,t⟩ := g
    exact h.signed_sum (ih u) (jh v) t
  | mul _ _ ih jh =>
    obtain ⟨_,u,_,v,t⟩ := g
    exact h.signed_product (ih u) (jh v) t
  | sub _ _ ih jh =>
    obtain ⟨a,u,b,v,t⟩ := g
    obtain ⟨_,p,r,pr,_⟩ := h.ground
    obtain ⟨o,ho⟩ := r.origin
    obtain ⟨y,op⟩ := p.solve ho (h.signed_axis (jh v)) (zero_axis ho)
    obtain ⟨s,sum⟩ := p.sum_exists ho (h.signed_axis (ih u)) ((p.vertical ho).mpr op).axes.2.1
    have rx := ((p.vertical ho).mpr t).axes.2.1
    have eq := p.add_assoc r pr h.no_box (p.commute ho t) op sum (p.plus_zero rx ho)
    exact eq ▸ h.signed_sum (ih u) (h.signed_opp (jh v) ⟨o,ho,op⟩) sum

#print axioms mark_sum
#print axioms mark_product
#print axioms mark_conj
#print axioms zero_fixed
#print axioms signed_cases
#print axioms signed_fixed
#print axioms signed_opp
#print axioms signed_step
#print axioms signed_sum
#print axioms signed_product
#print axioms int_literal
end Basic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
