import NativeFlowSlice

/-! Under the three joint conditions every permitted parameter has a
printed reading at the same marked indices. Changes fixing the unit
are either fixed or conjugate on the scalar line. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open NativeIncidencePlane (Origin Radial Conjugate)
open Projective (Mark)
variable {X : Type} {Q : X → X → Prop} {e f i x y j : X} {U V : X → X → Prop}

variable (h : Three Q e f i)
include h

private theorem printed_constant (hx : Origin Q x ∨ x=e) :
    ∃ U, At Q e i U x ∧ ∀ j, Mark Q e j → U j x := by
  have atx : PointRapidTo Q e f i (fun _ => x) x :=
    (arrival_iff h).mp (.inr ⟨hx,fun _ => rfl⟩)
  obtain ⟨C,read,rapid,lim⟩ := to_arrive h atx
  obtain ⟨U,pr,ind⟩ := trace_of_stream h C
  refine ⟨U,⟨pr,(ind.fast_iff h).mpr rapid,(ind.end_iff h x).mpr lim⟩,?_⟩
  intro j mj
  obtain ⟨n,key⟩ := (mark_iff_numeral h j).mp mj
  exact (ind key x).mpr (read n)

private theorem convert (u : Parameter Q e i U x) :
    ∃ A, At Q e i A x ∧ ∀ j, Mark Q e j → ∀ y, U j y → A j y := by
  rcases u with a|⟨hx,same⟩
  · exact ⟨_,a,fun _ _ _ t => t⟩
  · obtain ⟨A,arrival,read⟩ := printed_constant h hx
    exact ⟨A,arrival,fun j mj y g => ((same j mj y).mp g).symm ▸ read j mj⟩

private theorem at_axis (u : At Q e i U x) (read : U j y) : Radial Q e y := by
  obtain ⟨⟨_,_,_,_,out⟩,_⟩ := u
  obtain ⟨_,_,value⟩ := (out j y).mp read
  exact Site.radial h (site_iff_expr.mpr ⟨_,value⟩)

private theorem limit_axis (g : GraphClosed Q e i) (u : At Q e i U x) : Radial Q e x := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨Z,zero,read⟩ := printed_constant h (.inl ho)
  have add : Projective.plus Q e x o x := by
    apply g.plus u zero u
    intro j mj
    obtain ⟨n,key⟩ := (mark_iff_numeral h j).mp mj
    obtain ⟨C,ind⟩ := stream_of_trace h u.1
    obtain ⟨a,enc⟩ := encode h (C n)
    have ra := (ind key _).mpr enc
    exact ⟨a,o,a,ra,read j mj,ra,(projective_plus h _ _ _).mpr (p.plus_zero (at_axis h u ra) ho)⟩
  exact add.1

private theorem limit_turn (g : GraphClosed Q e i) (p : Relabel Q Q) (pe : p.send e=e)
    (u : At Q e i U x) (v : At Q e i V y)
    (each : ∀ j, Mark Q e j → ∃ a b, U j a ∧ V j b ∧ Conjugate Q e f (p.send a) b) :
    Conjugate Q e f (p.send x) y := by
  obtain ⟨_,m,r,pr,_⟩ := h.ground
  have panel := panel_of_three h
  have rx := limit_axis h g u
  rcases axis_dichotomy h pe with ⟨_,fix⟩|⟨_,star⟩
  · rw [fix x rx]
    apply (panel.star_iff _ _).mp
    apply g.star u v
    intro j mj
    obtain ⟨a,b,ra,rb,c⟩ := each j mj
    exact ⟨a,b,ra,rb,(panel.star_iff _ _).mpr (fix _ (at_axis h u ra) ▸ c)⟩
  · obtain ⟨o,ho⟩ := r.origin
    obtain ⟨Z,zero,read⟩ := printed_constant h (.inl ho)
    have add : Projective.plus Q e x o y := by
      apply g.plus u zero v
      intro j mj
      obtain ⟨a,b,ra,rb,c⟩ := each j mj
      have ray := at_axis h u ra
      have eq := r.functional m.grid r.origin m.make c (m.conj_involutive r pr h.no_box (star _ ray))
      exact ⟨a,o,b,ra,read j mj,rb,(projective_plus h _ _ _).mpr (eq.symm ▸ m.plus_zero ray ho)⟩
    have eq := m.single ho (m.plus_zero rx ho) ((projective_plus h _ _ _).mp add)
    exact eq ▸ m.conj_involutive r pr h.no_box (star _ rx)

theorem table_iff : TableLimits Q e f i ↔ GraphClosed Q e i := by
  have panel := panel_of_three h
  refine ⟨TableLimits.graph panel,fun g => ⟨g.finish,?_⟩⟩
  intro p pe A B C T D Z a b c t d z ha hb hc ht hd hz each
  obtain ⟨_,ua,ra⟩ := convert h ha
  obtain ⟨_,ub,rb⟩ := convert h hb
  obtain ⟨_,uc,rc⟩ := convert h hc
  obtain ⟨_,ut,rt⟩ := convert h ht
  obtain ⟨_,ud,rd⟩ := convert h hd
  obtain ⟨_,uz,rz⟩ := convert h hz
  refine panel.slice.mpr ⟨limit_turn h g p pe uc ut ?_,(panel.times_iff _ _ _).mp
    (g.times ub ut ud ?_),(panel.plus_iff _ _ _).mp (g.plus ua ud uz ?_)⟩
  · intro j mj
    obtain ⟨_,_,w,r,_,_,_,_,v,q,_,_,slice⟩ := each j mj
    exact ⟨w,r,rc j mj w v,rt j mj r q,(panel.slice.mp slice).1⟩
  · intro j mj
    obtain ⟨_,v,_,r,s,_,_,u,_,q,l,_,slice⟩ := each j mj
    exact ⟨v,r,s,rb j mj v u,rt j mj r q,rd j mj s l,
      (panel.times_iff _ _ _).mpr (panel.slice.mp slice).2.1⟩
  · intro j mj
    obtain ⟨u,_,_,_,s,y,r,_,_,_,l,w,slice⟩ := each j mj
    exact ⟨u,s,y,ra j mj u r,rd j mj s l,rz j mj y w,
      (panel.plus_iff _ _ _).mpr (panel.slice.mp slice).2.2⟩

#print axioms table_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
