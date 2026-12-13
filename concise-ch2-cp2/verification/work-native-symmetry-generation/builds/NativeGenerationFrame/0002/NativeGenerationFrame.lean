import NativeGenerationFrameSweep

/-! Conversely every reciprocal panel realizes the exchange by swapping
coordinates. For the full plane it suffices to ask for movement onto
the axis from one column, together with thinness of incidence rows. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Same Corner Grid Pairing)
open PencilMoves (zero_axis)
variable {X : Type} {Q S : X → X → Prop} {e f i o a b x y z w k : X}

def Switch (Q : X → X → Prop) (e f x y : X) :=
  ∃ a b, Grid Q e f a b x ∧ Grid Q e f b a y

theorem switch_action (p : ReciprocalPanel Q e f i) : PairAction Q e f (Switch Q e f) := by
  obtain ⟨hb,m,r,t⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  have total (x : X) : ∃ y, Switch Q e f x y := by
    obtain ⟨_,_,gx⟩ := m.grid.cover x
    obtain ⟨_,gy⟩ := m.make _ _ gx.2.1 gx.1
    exact ⟨_,_,_,gx,gy⟩
  refine ⟨total,?_,?_,?_⟩
  · intro y
    obtain ⟨_,_,_,gy,gx⟩ := total y
    exact ⟨_,_,_,gx,gy⟩
  · rintro _ _ u v sx sy ⟨_,_,gx,gy⟩
    obtain ⟨_,_,gu⟩ := m.grid.cover u
    obtain ⟨_,_,gv⟩ := m.grid.cover v
    obtain ⟨rfl,rfl⟩ := (m.row_labels r t hb gx gu).mp sx
    obtain ⟨rfl,rfl⟩ := (m.row_labels r t hb gy gv).mp sy
    exact ⟨_,_,gu,gv⟩
  · rintro _ _ _ _ ⟨_,_,gx,gu⟩ ⟨_,_,gy,gv⟩ z
    refine Direction.pairing_transport p (fun pair => ?_) z
    obtain ⟨_,_,_,_,_,_,_,_,ga,gb,ca,cb,ac,bd,sum⟩ := pair
    obtain ⟨rfl,rfl⟩ := m.point_labels r gx ga
    obtain ⟨rfl,rfl⟩ := m.point_labels r gy gb
    exact ⟨_,_,_,_,_,_,_,_,gu,gv,cb,ca,bd,ac,m.commute ho sum⟩

theorem flip_axes (p : ReciprocalPanel Q e f i) : FlipAxes Q e f := by
  obtain ⟨_,ho⟩ := p.incidence.origin
  refine ⟨_,bridge_of_pair p (switch_action p),
    ⟨_,_,p.incidence.axis ho (.inl rfl),p.incidence.mark ho⟩,?_⟩
  intro k x c r
  obtain ⟨a,_,g⟩ := p.incidence.cover x
  have d : Grid Q e f a a x := ⟨g.1,g.1,g.2.2.1,k,x,c,r,g.2.2.1,ident⟩
  exact ⟨_,_,d,d⟩

theorem frame (p : ReciprocalPanel Q e f i) : Frame Q e f := by
  have t := p.incidence
  obtain ⟨o,ho⟩ := t.origin
  have go := t.axis ho (zero_axis ho)
  refine ⟨t.origin,⟨f,t.upright,fun _ r hit => t.normal _ r ((p.symmetric _ _).mp hit)⟩,
    t.projection,t.cover,?_,?_,fun _ edge => (p.symmetric _ _).mp edge,flip_axes p⟩
  · intro x tests
    obtain ⟨_,_,g⟩ := t.cover x
    have low : Same Q e x o := fun _ r =>
      ⟨fun j => (tests _ (.inl r) j).elim,fun j => (ho _ j).elim⟩
    have high : Same Q f x o := fun _ r =>
      ⟨fun j => (tests _ (.inr r) j).elim,fun j => (ho _ j).elim⟩
    have h := t.first g go low
    have k := t.second p.movements g go high
    exact t.strip _ _ _ ho (k ▸ g) ▸ h.symm ▸ ho
  · intro a x r rows
    obtain ⟨_,_,g⟩ := t.cover x
    obtain ⟨rfl,rfl⟩ := t.coords p.movements g (t.axis ho r) rows
    exact t.strip _ _ _ ho g

theorem Frame.plane (h : Frame Q e f) (m : Movements Q e) (r : MirrorAt Q e f)
    (thin : Thin Q) (sw : Sweep Q e) : PlaneData Q e f := by
  refine ⟨h.incidence m sw,m,r,?_⟩
  intro x
  obtain ⟨_,_,d,s,r⟩ := h.transitive m sw x
  exact ⟨_,_,d,s,r,fun _ t => thin (d.flip.same_row s t)⟩

theorem frame_iff : PlaneData Q e f ↔
    Frame Q e f ∧ Movements Q e ∧ MirrorAt Q e f ∧ Thin Q ∧ Sweep Q e := by
  constructor
  · intro d
    obtain ⟨_,m⟩ := Direction.plane_iff.mp d
    exact ⟨frame m.panel,d.motion,d.mirror,m.thin,fun x _ => m.directions x⟩
  · rintro ⟨h,m,r,t,s⟩
    exact h.plane m r t s

#print axioms switch_action
#print axioms flip_axes
#print axioms frame
#print axioms Frame.plane
#print axioms frame_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
