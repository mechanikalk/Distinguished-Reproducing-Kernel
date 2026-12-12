import NativePolarLawSolution

/-! Natural marks and signed literals on the radial. All output
numerals are built by the successor drawing. No evaluation of integer
syntax, or addition or multiplication on indices, is needed. -/
set_option genInjectivity false
set_option maxHeartbeats 3100000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Plus Times Conjugate Opposite Numeral)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z o t u a b c : X}

def PositiveMark (Q : X → X → Prop) (e f x : X) :=
  ∃ n : Nat, Numeral Q e f n.succ x

def PositiveRatio (Q : X → X → Prop) (e f x : X) :=
  ∃ d a, PositiveMark Q e f d ∧ PositiveMark Q e f a ∧ Times Q e f d x a

def NonnegRatio (Q : X → X → Prop) (e f x : X) := Origin Q x ∨ PositiveRatio Q e f x

def FiniteReal (Q : X → X → Prop) (e f x : X) :=
  ∃ d a, PositiveMark Q e f d ∧ LiteralPoint Q e f a ∧ Times Q e f d x a

theorem numeral_radial {n : Nat} (g : Numeral Q e f n x) : Radial Q e x := by
  refine Nat.rec (motive := fun m => Numeral Q e f m x → Radial Q e x)
    (fun h => zero_axis h) ?_ n g
  intro m _ h
  obtain ⟨_,_,s⟩ := h
  exact s.1

namespace PositiveMark

theorem axis (h : PositiveMark Q e f x) : Radial Q e x := by
  obtain ⟨_,g⟩ := h
  exact numeral_radial g

theorem literal (h : PositiveMark Q e f x) : LiteralPoint Q e f x := by
  obtain ⟨n,g⟩ := h
  exact ⟨.ofNat n.succ,g⟩

private theorem advance {n : Nat} (h : Numeral Q e f n x) (u : Plus Q e f x e y) :
    Numeral Q e f n.succ y := ⟨x,h,u⟩

theorem step (h : PositiveMark Q e f x) (u : Plus Q e f x e y) : PositiveMark Q e f y := by
  obtain ⟨n,g⟩ := h
  exact ⟨n.succ,advance (n:=n.succ) g u⟩

end PositiveMark

namespace LocalBook.Three
variable (h : Three Q e f i)
include h

theorem positive_unit : PositiveMark Q e f e := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  exact ⟨0,o,ho,p.commute ho (p.plus_zero (.inl rfl) ho)⟩

theorem mark_nonzero (hx : PositiveMark Q e f x) : ¬ Origin Q x := by
  obtain ⟨n,g⟩ := hx
  intro zero
  obtain ⟨_,p,r,_,_⟩ := h.ground
  have er : Radial Q e e := .inl rfl
  obtain ⟨j,hj,hx⟩ := g
  have den : IntegerTerm.Draw Q e f (.add (.nat n) .one) x := ⟨j,hj,e,rfl,hx⟩
  have z := p.times_one r (zero_axis zero)
  have xx : Times Q e f x x x :=
    ⟨x,e,p.on_axis (zero_axis zero) zero,p.on_axis er zero,zero_axis zero⟩
  have ex : Times Q e f e x x := ⟨e,e,p.on_axis er zero,p.on_axis er zero,er⟩
  let c : GaussianCode := ⟨0,0,n⟩
  have test : IntegerTerm.Equal Q e f (.mul (.lit 0) .one) (.mul (.nat 0) (PointCode.den c)) :=
    ⟨x,⟨x,zero,e,rfl,z⟩,x,zero,x,den,xx⟩
  have a : PointEncoded Q e f i c x := ⟨.zero,⟨test,test⟩,zero⟩
  have b : PointEncoded Q e f i c e :=
    ⟨.one,⟨⟨x,⟨x,zero,e,rfl,z⟩,e,rfl,x,den,ex⟩,test⟩,rfl⟩
  exact p.unit_from_reflection r (h.code_unique a b ▸ zero)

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

theorem mark_conj (hx : PositiveMark Q e f x) : Conjugate Q e f x x := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨n,hn⟩ := hx
  refine Nat.rec (motive := fun m => ∀ {a}, Numeral Q e f m a → Conjugate Q e f a a)
    (fun g => h.point.finite.fixZero _ g) ?_ n.succ hn
  · intro m ih a ha
    obtain ⟨_,hb,k⟩ := ha
    obtain ⟨_,ca⟩ := p.conjugate_exists r k.1
    exact p.single ho ((p.conj_plus r (ih hb) (p.conj_unit r) ca).mp k) k ▸ ca

theorem ratio_unit : PositiveRatio Q e f e := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  exact ⟨e,e,h.positive_unit,h.positive_unit,p.times_one r (.inl rfl)⟩

theorem ratio_nonzero (hx : PositiveRatio Q e f x) : ¬ Origin Q x := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,_,_,m,t⟩ := hx
  exact (p.factors_nonzero r s t (h.mark_nonzero m)).2

theorem real_one : FiniteReal Q e f e := by
  obtain ⟨d,a,b,c,t⟩ := h.ratio_unit
  exact ⟨d,a,b,c.literal,t⟩

theorem real_zero (ho : Origin Q o) : FiniteReal Q e f o :=
  ⟨e,o,h.positive_unit,⟨.ofNat 0,ho⟩,h.ground.2.moves.one_times (zero_axis ho)⟩

theorem real_axis (hx : FiniteReal Q e f x) : Radial Q e x := by
  obtain ⟨_,_,_,_,t⟩ := hx
  have q := h.drawing_comm t
  obtain ⟨_,_,g,_⟩ := q
  exact g.1

#print axioms positive_unit
#print axioms mark_nonzero
#print axioms mark_sum
#print axioms mark_product
#print axioms mark_conj
#print axioms ratio_unit
#print axioms ratio_nonzero
#print axioms real_one
#print axioms real_zero
#print axioms real_axis
end LocalBook.Three
end Concise.NativeIncidenceDiagram
