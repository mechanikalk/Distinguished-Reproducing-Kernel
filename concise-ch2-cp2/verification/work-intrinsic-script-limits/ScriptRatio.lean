import ModReturnPair

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Times Opposite Conjugate)
open NativeIncidenceDiagram (NormGraph)
open PencilMoves (product_axis)

variable {X : Type} {Q : X → X → Prop} {e f i x y z a b j o : X}
variable (h : Basis.Basic Q e f i)
include h

theorem zero_at (ho : Origin Q o) : Flow.At Q e i (Basis.Still Q e o) o :=
  ⟨h.turning.still_printed ho,h.turning.still_fast ho,fun _ _ =>
    ⟨o,.zero ho,fun _ _ _ _ u => .inl u.2⟩⟩

theorem minus_norm (op : Opposite Q e f e j) : NormGraph Q e f j e := by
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

theorem incident_norms (nx : NormGraph Q e f x a) (ny : NormGraph Q e f y b)
    (edge : Q x y) : Times Q e f a b e := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,cx,mx⟩ := nx
  obtain ⟨_,cy,my⟩ := ny
  obtain ⟨_,prod,op⟩ := (cy.2.2 x cx.1).mp edge
  exact Basis.norm_product h.panel ⟨_,cx,mx⟩
    ⟨_,p.conj_involutive r s h.no_box cy,h.drawing_comm my⟩ (minus_norm h op) prod

/-- The covered endpoint of the quotient's polar edge orients the
    ratio. The witness is a printed graph, even at zero. -/
theorem ratio_cases (cover : ∀ x y, Radial Q e x → Radial Q e y → Q x y →
    (∃ U, Flow.At Q e i U x) ∨ (∃ U, Flow.At Q e i U y))
    (nx : NormGraph Q e f x a) (ny : NormGraph Q e f y b) :
    (∃ z d U, Flow.At Q e i U z ∧ NormGraph Q e f z d ∧ Times Q e f a d b) ∨
    (∃ z d U, Flow.At Q e i U z ∧ NormGraph Q e f z d ∧ Times Q e f b d a) := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,cx,mx⟩ := nx
  have ar := product_axis mx
  have br := norm_output ny
  rcases p.origin_split r cx.1 with ox|hx
  · have oa := (p.norm_zero r s cx (h.drawing_comm mx)).mpr ox
    have ba : Times Q e f b a a := ⟨b,e,p.on_axis br oa,p.on_axis (.inl rfl) oa,br⟩
    exact .inr ⟨_,_,_,zero_at h ox,⟨_,cx,mx⟩,ba⟩
  obtain ⟨u,c,nu,mul⟩ := Basis.norm_ratio h.panel ⟨_,cx,mx⟩ hx ny
  have ru := norm_input nu
  rcases p.origin_split r ru with zero|live
  · exact .inl ⟨_,_,_,zero_at h zero,nu,mul⟩
  obtain ⟨v,rv,edge⟩ := p.radial_hit r s ru live
  rcases cover _ _ ru rv edge with ⟨_,hit⟩|⟨_,hit⟩
  · exact .inl ⟨_,_,_,hit,nu,mul⟩
  obtain ⟨d,nv⟩ := Basis.norm_axis h.panel rv
  have inv := incident_norms h nu nv edge
  obtain ⟨_,mv⟩ := p.product_exists r s br (norm_output nv)
  exact .inr ⟨_,_,_,hit,nv,p.mul_assoc r s h.no_box mul inv mv (p.times_one r ar) ▸ mv⟩

#print axioms zero_at
#print axioms minus_norm
#print axioms incident_norms
#print axioms ratio_cases
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
