import NativeTableResponseUncalibrated

/-! The two orders can be compared at the final advance of any nonempty
clock. The argument does not prescribe a stopping length or a sample. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Generation
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {e f o r : X}

theorem arbitrary_comm (p : Spine Q e f o) (resp : Responds Q e K)
    (t : K e e r) (ne : r≠e) (one : ∀ x y z w, K x y z → K x y w → z=w) :
    Abelian Q e f := by
  have ident := identity_dilation Q
  have re : Radial Q e e := .inl rfl
  obtain ⟨_,stop,clock⟩ := (resp Eq Eq e e e ident ident rfl rfl re
    (fun _ _ => Iff.rfl) r).mp t
  rcases clock.cases with ⟨eq,_⟩|⟨_,q,earlier,_,tick⟩
  · exact (ne eq).elim
  intro x k a xk
  have m := Seed.moves p.incidence p.moves
  obtain ⟨rx,rk⟩ := product_axes xk
  obtain ⟨_,kx⟩ := p.product rk rx
  obtain ⟨h,ea⟩ := m.sum_exists p.origin re (product_axis xk)
  obtain ⟨b,eb⟩ := m.sum_exists p.origin re (product_axis kx)
  suffices eq : h=b from (m.cancel p.origin (eq ▸ ea) eb).symm ▸ kx
  rcases p.split ea.1 with zero|nh
  · obtain rfl := p.pin zero
    have zz := p.times_zero_left (zero_axis p.origin)
    have eq := sandwich_cancel p xk kx ea eb (p.times_zero_left eb.1) zz zz zz
    exact m.single p.origin (eq ▸ ea) eb
  obtain ⟨U,u,ux⟩ := p.moves.dilations x rx
  obtain ⟨V,v,vk⟩ := p.moves.dilations k rk
  have replay : ∃ w, Radial Q e w ∧ ¬ Origin Q w ∧ Path Q e U V w q := by
    refine earlier (fun _ j => ∃ w, Radial Q e w ∧ ¬ Origin Q w ∧ Path Q e U V w j)
      ⟨e,re,p.unit,(start Q e U V).path⟩ ?_
    rintro _ _ _ _ ⟨_,rw,nw,prev⟩ _ tick'
    obtain ⟨_,mul⟩ := p.product ea.1 rw
    exact ⟨_,product_axis mul,p.product_nonzero nh nw mul,
      prev.next (.inl ((advance_iff p u v ux vk xk ea rw).mpr mul)) tick'⟩
  obtain ⟨w,rw,nw,prev⟩ := replay
  obtain ⟨_,hw⟩ := p.product ea.1 rw
  obtain ⟨_,bw⟩ := p.product eb.1 rw
  obtain ⟨y,adj⟩ := adjoint_exists p rk
  have same := resp U V x y k u v ux vk adj.1 (probe_adjoint p (adj.reverse p))
  have left := (same _).mpr ⟨_,stop,
    prev.next (.inl ((advance_iff p u v ux vk xk ea rw).mpr hw)) tick⟩
  have right := (same _).mpr ⟨_,stop,
    prev.next (.inr ((advance_iff p v u vk ux kx eb rw).mpr bw)) tick⟩
  exact p.cancel_right nw ((one x y _ _ left right) ▸ hw) bw

#print axioms arbitrary_comm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
