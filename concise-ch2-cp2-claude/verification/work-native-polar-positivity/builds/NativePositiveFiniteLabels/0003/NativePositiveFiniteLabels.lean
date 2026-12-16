import NativePositiveFiniteGaussian

/-! The two finite coefficients determine a drawing and every such
drawing determines both coefficients uniquely. Reflection extracts
twice the real coefficient, and cancellation of the imaginary mark
then recovers the other one. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram.LocalBook.Three
open NativeIncidencePlane (Origin Radial Plus Times Conjugate Numeral)
open PencilMoves (cancel_factor)
variable {X : Type} {Q : X → X → Prop} {e f i a b c d u v x z w : X}

private theorem numeral_term {n : Nat} (hn : Numeral Q e f n x) : Drawn Q e f i x := by
  refine Nat.rec (motive := fun k => ∀ y, Numeral Q e f k y → Drawn Q e f i y)
    (fun _ h => ⟨.zero,h⟩) ?_ n x hn
  rintro _ ih _ ⟨y,hy,g⟩
  obtain ⟨t,gt⟩ := ih y hy
  exact ⟨.add t .one,y,gt,e,rfl,g⟩

private theorem literal_term (hx : LiteralPoint Q e f x) : Drawn Q e f i x := by
  obtain ⟨a,h⟩ := hx
  cases a with
  | ofNat n => exact numeral_term (n:=n) h
  | negSucc n =>
    obtain ⟨y,hy,k⟩ := h
    obtain ⟨t,ht⟩ := numeral_term (i:=i) (n:=n.succ) hy
    exact ⟨.neg t,y,ht,k⟩

variable (h : Three Q e f i)
include h

theorem real_drawn (hx : FiniteReal Q e f x) : Drawn Q e f i x := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨d,a,hd,ha,dx⟩ := hx
  obtain ⟨v,hv,_,inv,_⟩ := p.right_inverse r s hd.axis (h.mark_nonzero hd)
  obtain ⟨_,prod⟩ := p.product_exists r s hv (h.signed_axis ha)
  have eq := p.undo r s h.no_box (h.drawing_comm inv) dx prod
  obtain ⟨td,dd⟩ := literal_term (i:=i) hd.literal
  obtain ⟨ta,da⟩ := literal_term (i:=i) ha
  exact ⟨.mul (.inv td) ta,v,⟨d,dd,inv⟩,a,da,eq.symm ▸ prod⟩

theorem drawn_iff_gaussian : Drawn Q e f i x ↔ FiniteGaussian Q e f i x := by
  refine ⟨h.finite_gaussian,?_⟩
  rintro ⟨a,b,c,ha,hb,ib,ax⟩
  obtain ⟨ta,da⟩ := h.real_drawn ha
  obtain ⟨tb,db⟩ := h.real_drawn hb
  exact ⟨.add ta (.mul .imag tb),a,da,c,⟨i,rfl,b,db,ib⟩,ax⟩

theorem real_trace (ca : Conjugate Q e f a a) (cb : Conjugate Q e f b b)
    (ib : Times Q e f i b c) (ax : Plus Q e f a c x) (cx : Conjugate Q e f x z)
    (sum : Plus Q e f z x w) (two : Plus Q e f e e d) : Times Q e f d a w := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,bb⟩ := p.product_exists r s cb.1 cb.1
  obtain ⟨_,cd,⟨_,ho,opp⟩,_⟩ := h.imag_term cb ib bb
  have star := (p.conj_plus r ca cd cx).mp ax
  obtain ⟨_,xd⟩ := p.sum_exists ho ax.1 cd.2.1
  have eq := p.add_assoc r s h.no_box ax opp xd (p.plus_zero ca.1 ho)
  have twice := p.regroup r s h.no_box star (p.commute ho (eq ▸ xd)) sum
  obtain ⟨_,prod⟩ := p.product_exists r s two.1 ca.1
  have g := p.right_dist r s h.no_box two (p.one_times ca.1) (p.one_times ca.1) prod
  exact p.single ho g twice ▸ prod

theorem gaussian_unique (ha : FiniteReal Q e f a) (hb : FiniteReal Q e f b)
    (ib : Times Q e f i b c) (ax : Plus Q e f a c x)
    (hu : FiniteReal Q e f u) (hv : FiniteReal Q e f v)
    (iv : Times Q e f i v d) (ux : Plus Q e f u d x) : a=u ∧ b=v := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,cx⟩ := p.conjugate_exists r ax.1
  obtain ⟨_,sum⟩ := p.sum_exists ho cx.2.1 ax.1
  obtain ⟨_,two⟩ := p.sum_exists ho (.inl rfl) (.inl rfl)
  have l := h.real_trace (h.real_conj ha) (h.real_conj hb) ib ax cx sum two
  have k := h.real_trace (h.real_conj hu) (h.real_conj hv) iv ux cx sum two
  have eq := cancel_factor (p.full_rays r s) (h.two_nonzero two) l k
  exact ⟨eq,cancel_factor (p.full_rays r s) h.imag_nonzero
    (p.cancel ho (eq ▸ ax) ux ▸ ib) iv⟩

theorem real_iff_fixed_drawing :
    FiniteReal Q e f x ↔ Drawn Q e f i x ∧ Conjugate Q e f x x := by
  refine ⟨fun hx => ⟨h.real_drawn hx,h.real_conj hx⟩,?_⟩
  rintro ⟨hx,fix⟩
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,ha,hb,ib,ax⟩ := h.finite_gaussian hx
  obtain ⟨_,two⟩ := p.sum_exists ho (.inl rfl) (.inl rfl)
  obtain ⟨_,m⟩ := p.product_exists r s two.1 fix.1
  have xx := p.right_dist r s h.no_box two (p.one_times fix.1) (p.one_times fix.1) m
  have trace := h.real_trace (h.real_conj ha) (h.real_conj hb) ib ax fix xx two
  exact cancel_factor (p.full_rays r s) (h.two_nonzero two) trace m ▸ ha

#print axioms real_iff_fixed_drawing
#print axioms numeral_term
#print axioms literal_term
#print axioms real_drawn
#print axioms drawn_iff_gaussian
#print axioms real_trace
#print axioms gaussian_unique
end Concise.NativeIncidenceDiagram.LocalBook.Three
