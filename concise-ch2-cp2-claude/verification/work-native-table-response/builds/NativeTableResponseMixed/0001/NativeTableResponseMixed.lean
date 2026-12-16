import NativeTableResponseMiddle
import NativeTableResponseMixedBase

/-! Replay all but the last step with one multiplier. The resulting
point commutes with that multiplier. Taking the alternate last step
gives a label on the same reference line, hence another commuting point.
Cancel the penultimate point and remove the shifts by the unit. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Generation
open NativeIncidencePlane (Origin Radial)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop} {e f o r : X}

theorem response_mixed (p : Spine Q e f o) (probes : PreservesProbes Q K)
    (resp : Responds Q e K) (t : K e e r) (ne : r≠e) : Mixed Q e f := by
  have ident := identity_dilation Q
  have re : Radial Q e e := .inl rfl
  obtain ⟨_,stop,clock⟩ := (resp Eq Eq e e e ident ident rfl rfl re
    (fun _ _ => Iff.rfl) r).mp t
  rcases clock.cases with ⟨eq,_⟩|⟨_,q,earlier,_,tick⟩
  · exact (ne eq).elim
  intro x k a b z xk kx ab
  have m := Seed.moves p.incidence p.moves
  obtain ⟨rx,rk⟩ := product_axes xk
  obtain ⟨h,ea⟩ := m.sum_exists p.origin re (product_axis xk)
  obtain ⟨j,eb⟩ := m.sum_exists p.origin re (product_axis kx)
  refine commutes_unshift p ea eb ?_ ab
  rcases p.split ea.1 with zero|nh
  · obtain rfl := p.pin zero
    exact ⟨_,p.times_zero_left eb.1,p.times_zero_right eb.1⟩
  obtain ⟨U,u,ux⟩ := p.moves.dilations x rx
  obtain ⟨V,v,vk⟩ := p.moves.dilations k rk
  let Reach := fun s => ∃ w, Radial Q e w ∧ ¬ Origin Q w ∧
    CommutesWith Q e f h w ∧ Path Q e U V w s
  have replay : Reach q := by
    refine earlier (fun _ s => Reach s)
      ⟨e,re,p.unit,commutes_start p ea.1,(start Q e U V).path⟩ ?_
    rintro _ _ _ _ ⟨_,rw,nw,c,prev⟩ _ tick'
    obtain ⟨_,mul⟩ := p.product ea.1 rw
    exact ⟨_,product_axis mul,p.product_nonzero nh nw mul,commutes_step p c mul,
      prev.next (.inl ((advance_iff p u v ux vk xk ea rw).mpr mul)) tick'⟩
  obtain ⟨_,rw,nw,c,prev⟩ := replay
  obtain ⟨_,jw⟩ := p.product eb.1 rw
  obtain ⟨y,adj⟩ := adjoint_exists p rk
  have same := resp U V x y k u v ux vk adj.1 (probe_adjoint p (adj.reverse p))
  have label := (same _).mpr ⟨_,stop,
    prev.next (.inr ((advance_iff p v u vk ux kx eb rw).mpr jw)) tick⟩
  have test := (project_label p probes (line_pair p rx (adj.reverse p) xk)).mp label
  exact commutes_cancel p c nw jw (response_commutes p resp (product_axis xk) ea test)

theorem Uncalibrated.mixed (d : Uncalibrated K e f o) : Mixed (KernelEdges K) e f := by
  obtain ⟨_,t⟩ := d.2.2.2
  exact response_mixed d.1.spine d.2.1 d.2.2.1 t (d.nonempty t)

#print axioms response_mixed
#print axioms Uncalibrated.mixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
