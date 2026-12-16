import NativeProfilePathLanguage

/-! For a nonzero radial point, the polar edge supplies a reached
endpoint. The norms of its two endpoints multiply to the unit.
This orients every pair of squared lengths without selecting a
function of quotient representatives. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Plus Times Conjugate Opposite)
open PencilMoves (zero_axis product_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c u v w j o : X}

variable (h : Three Q e f i)
include h

theorem reached_zero (ho : Origin Q o) : PointReached Q e f i o := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  have t := p.times_one r (zero_axis ho)
  have he := p.commute ho (p.plus_zero (.inl rfl) ho)
  have eq : IntegerTerm.Equal Q e f (.mul (.lit 0) .one)
      (.mul (.nat 0) (.add (.nat 0) .one)) :=
    ⟨o,⟨o,ho,e,rfl,t⟩,o,ho,e,⟨o,ho,e,rfl,he⟩,t⟩
  exact ⟨fun _ => o,⟨fun _ => ⟨0,0,0⟩,fun _ => ⟨.zero,⟨eq,eq⟩,ho⟩,
    fun n _ _ _ _ => h.self_near _ n⟩,fun _ _ => ⟨0,fun _ _ => .inl rfl⟩⟩

theorem norm_times (nx : NormGraph Q e f x a) (ny : NormGraph Q e f y b)
    (nz : NormGraph Q e f z c) (m : Times Q e f x y z) : Times Q e f a b c := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,cx,mx⟩ := nx
  obtain ⟨_,cy,my⟩ := ny
  obtain ⟨_,cz,mz⟩ := nz
  exact p.norm_scale r s h.no_box h.drawing_comm cx cy cz m
    (h.drawing_comm mx) (h.drawing_comm my) (h.drawing_comm mz)

theorem norm_of_axis (hx : Radial Q e x) : ∃ a, NormGraph Q e f x a := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,cx⟩ := p.conjugate_exists r hx
  obtain ⟨_,mx⟩ := p.product_exists r s cx.2.1 hx
  exact ⟨_,_,cx,mx⟩

theorem norm_minus_one (op : Opposite Q e f e j) : NormGraph Q e f j e := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨o,ho,add⟩ := op
  have hj := ((p.vertical ho).mpr add).axes.2.1
  have neg : Opposite Q e f e j := ⟨o,ho,add⟩
  obtain ⟨_,cj⟩ := p.conjugate_exists r hj
  obtain ⟨_,hz,sum⟩ := (p.conj_opposite r (p.conj_unit r) cj).mp neg
  have fix : Conjugate Q e f j j := p.cancel ho ((p.zero_unique hz ho) ▸ sum) add ▸ cj
  obtain ⟨_,prod⟩ := p.product_exists r s hj hj
  obtain ⟨_,hw,t⟩ := p.mul_neg_one r s neg prod
  exact ⟨_,fix,p.cancel ho ((p.zero_unique hw ho) ▸ t) (p.commute ho add) ▸ prod⟩

theorem edge_norms (nx : NormGraph Q e f x a) (ny : NormGraph Q e f y b)
    (edge : Q x y) : Times Q e f a b e := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,cx,mx⟩ := nx
  obtain ⟨_,cy,my⟩ := ny
  obtain ⟨_,prod,op⟩ := (cy.2.2 x cx.1).mp edge
  exact norm_times h ⟨_,cx,mx⟩ ⟨_,p.conj_involutive r s h.no_box cy,h.drawing_comm my⟩
    (norm_minus_one h op) prod

theorem reached_or_reciprocal (nx : NormGraph Q e f x a) :
    PointReached Q e f i x ∨
      ∃ y b, PointReached Q e f i y ∧ NormGraph Q e f y b ∧ Times Q e f a b e := by
  obtain ⟨_,p,r,s,k⟩ := h.ground
  obtain ⟨_,cx,mx⟩ := nx
  rcases p.origin_split r cx.1 with ox|hx
  · exact .inl (reached_zero h ox)
  obtain ⟨y,hy,edge⟩ := p.radial_hit r s cx.1 hx
  rcases k.hit _ _ cx.1 hy edge with hit|hit
  · exact .inl hit
  obtain ⟨_,ny⟩ := norm_of_axis h hy
  exact .inr ⟨_,_,hit,ny,edge_norms h ⟨_,cx,mx⟩ ny edge⟩

theorem ratio_cases (nx : NormGraph Q e f x a) (ny : NormGraph Q e f y b) :
    RatioStep Q e f i a b ∨ RatioStep Q e f i b a := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,cx,mx⟩ := nx
  obtain ⟨_,cy,my⟩ := ny
  have ar := product_axis mx
  have br := product_axis my
  rcases p.origin_split r cx.1 with ox|hx
  · have oa := (p.norm_zero r s cx (h.drawing_comm mx)).mpr ox
    have ba : Times Q e f b a a := ⟨b,e,p.on_axis br oa,p.on_axis (.inl rfl) oa,br⟩
    exact .inr ⟨_,_,reached_zero h ox,⟨_,cx,mx⟩,ba⟩
  obtain ⟨_,_,_,nu,_,mul⟩ := h.norm_ratio ⟨_,cx,mx⟩ hx ⟨_,cy,my⟩
  rcases reached_or_reciprocal h nu with hit|⟨v,d,hit,nv,inv⟩
  · exact .inl ⟨_,_,hit,nu,mul⟩
  have dr : Radial Q e d := by obtain ⟨_,_,m⟩ := nv; exact product_axis m
  obtain ⟨_,mv⟩ := p.product_exists r s br dr
  exact .inr ⟨_,_,hit,nv,p.mul_assoc r s h.no_box mul inv mv (p.times_one r ar) ▸ mv⟩

#print axioms reached_zero
#print axioms norm_times
#print axioms norm_of_axis
#print axioms norm_minus_one
#print axioms edge_norms
#print axioms reached_or_reciprocal
#print axioms ratio_cases
end Concise.NativeIncidenceDiagram.LocalBook.Profile
