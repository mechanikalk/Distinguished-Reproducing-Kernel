import AlignIncidence

/- Each nonzero matched coordinate has a matched polar neighbour.
   That single incidence test determines the coordinate even on a
   proper subset of the two planes. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial)

variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y : X} {l m j' p q : Y}

theorem EndpointAxis.radial (g : EndpointAxis Q e f i R l m j' x p)
    (h : Three Q e f i) : Radial Q e x := by
  rcases g with ⟨_,lim,_⟩ | ⟨_,_,_,rx,_⟩
  · exact endpoint_radial h lim
  exact rx

theorem EndpointAxis.to_grid (g : EndpointAxis Q e f i R l m j' x p)
    (h : Three Q e f i) (k : Three R l m j') : EndpointGrid Q e f i R l m j' x p := by
  obtain ⟨o,ho⟩ := h.ground.2.reflection.origin
  obtain ⟨u,hu⟩ := k.ground.2.reflection.origin
  exact ⟨x,o,p,u,h.ground.2.moves.on_axis (g.radial h) ho,
    k.ground.2.moves.on_axis (g.flip.radial k) hu,g,
    endpoint_of_common h k (Profile.Common.zero h k ho hu)⟩

theorem EndpointIncidence.axis_unique (d : EndpointIncidence Q e f i R l m j')
    (h : Three Q e f i) (k : Three R l m j') (xp : EndpointAxis Q e f i R l m j' x p)
    (xq : EndpointAxis Q e f i R l m j' x q) : p=q := by
  obtain ⟨_,u,r,s,_⟩ := h.ground
  obtain ⟨_,v,w,t,_⟩ := k.ground
  have rx := xp.radial h
  have rp := xp.flip.radial k
  have rq := xq.flip.radial k
  have zero := d.zero h k xp rx rp
  rcases u.origin_split r rx with ox|nx
  · exact v.zero_unique (zero.mp ox) ((d.zero h k xq rx rq).mp ox)
  have mate : ∃ a b, EndpointAxis Q e f i R l m j' a b ∧ Q a x ∧ R b p := by
    rcases xp with g|⟨a,b,g,_,_,ax,bp⟩
    · obtain ⟨a,ra,xa⟩ := u.radial_hit r s rx nx
      obtain ⟨b,rb,pb⟩ := v.radial_hit w t rp (fun op => nx (zero.mpr op))
      exact ⟨a,b,.inr ⟨x,p,g,ra,rb,xa,pb⟩,(h.symmetric x a).mp xa,(k.symmetric p b).mp pb⟩
    exact ⟨a,b,.inl g,ax,bp⟩
  obtain ⟨_,_,ab,ax,bp⟩ := mate
  exact polar_single k (ab.flip.radial k) rp rq bp
    ((d (ab.to_grid h k) (xq.to_grid h k)).mp ax)

theorem EndpointIncidence.axis_eq (d : EndpointIncidence Q e f i R l m j')
    (h : Three Q e f i) (k : Three R l m j') (xp : EndpointAxis Q e f i R l m j' x p)
    (yq : EndpointAxis Q e f i R l m j' y q) : x=y ↔ p=q := by
  constructor
  · rintro rfl
    exact d.axis_unique h k xp yq
  rintro rfl
  exact EndpointIncidence.axis_unique (EndpointIncidence.flip d) k h xp.flip yq.flip

theorem EndpointIncidence.rows (d : EndpointIncidence Q e f i R l m j')
    (h : Three Q e f i) (k : Three R l m j') (xp : EndpointGrid Q e f i R l m j' x p)
    (yq : EndpointGrid Q e f i R l m j' y q) : SameRow Q x y ↔ SameRow R p q := by
  obtain ⟨_,u,r,s,_⟩ := h.ground
  obtain ⟨_,v,w,t,_⟩ := k.ground
  obtain ⟨_,_,_,_,gx,gp,first,second⟩ := xp
  obtain ⟨_,_,_,_,gy,gq,third,fourth⟩ := yq
  exact (u.row_labels r s h.no_box gx gy).trans
    ((and_congr (d.axis_eq h k first third) (d.axis_eq h k second fourth)).trans
      (v.row_labels w t k.no_box gp gq).symm)

theorem swept_rows (h : Three Q e f i) (k : Three R l m j') (sw : Sweep Q e) (sv : Sweep R l)
    (xp : EndpointGrid Q e f i R l m j' x p) (yq : EndpointGrid Q e f i R l m j' y q) :
    SameRow Q x y ↔ SameRow R p q :=
  EndpointIncidence.rows (swept_incidence h k sw sv) h k xp yq

#print axioms EndpointAxis.radial
#print axioms EndpointAxis.to_grid
#print axioms EndpointIncidence.axis_unique
#print axioms EndpointIncidence.axis_eq
#print axioms EndpointIncidence.rows
#print axioms swept_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
