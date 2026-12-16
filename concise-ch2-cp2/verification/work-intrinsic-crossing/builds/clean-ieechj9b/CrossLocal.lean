import CrossBase

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)

/- The first radial fixes one coordinate of a prospective common
   neighbour. Off that radial the other equation determines its height.
   On the radial a shared neighbour forces equality. -/
theorem horizontal_cross (h : Three Q e f i) (rx : Radial Q e x) (y : X) :
    ∃ z, (∀ t, Q x t → Q y t → Q x z ∧ Q y z) ∧
      ((∀ t, Q x t → ¬ Q y t) → Origin Q z) ∧
      (SameRow Q x y → Radial Q x z) := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  rcases p.origin_split r rx with hx|nx
  · exact ⟨x,fun _ hit _ => False.elim (hx _ hit),fun _ => hx,fun _ => .inl rfl⟩
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨m,rm,xm⟩ := p.radial_hit r s rx nx
  obtain ⟨a,b,gy⟩ := p.grid.cover y
  rcases p.origin_split r gy.2.1 with hb|nb
  · have chain {v : X} (rv : Radial Q e v) : Radial Q x v := by
      rcases p.axis_split r rx rv with eq|ne
      · exact .inl eq
      right
      rintro ⟨t,xt,vt⟩
      obtain ⟨_,_,gt⟩ := p.grid.cover t
      exact ne (polar_single h gt.1 rx rv
        ((gt.2.2.1 _ rx).mpr ((h.symmetric _ _).mp xt))
        ((gt.2.2.1 _ rv).mpr ((h.symmetric _ _).mp vt)))
    have ry : Radial Q e y := (p.grid.strip _ _ _ hb gy).symm ▸ gy.1
    rcases chain ry with rfl|none
    · exact ⟨m,fun _ _ _ => ⟨xm,xm⟩,fun bad => False.elim (bad m xm xm),fun _ => chain rm⟩
    · exact ⟨o,fun t xt yt => False.elim (none ⟨t,xt,yt⟩),fun _ => ho,fun _ => zero_axis ho⟩
  obtain ⟨_,cm⟩ := p.conjugate_exists r rm
  obtain ⟨_,first⟩ := p.product_exists r s gy.1 cm.2.1
  obtain ⟨_,opp,ii⟩ := h.square
  obtain ⟨_,add⟩ := p.solve ho (product_axis first) (product_axis ii)
  have rt := ((p.vertical ho).mpr add).axes.2.1
  obtain ⟨_,rw,second,_⟩ := p.divide s gy.2.1 nb rt
  obtain ⟨_,star⟩ := p.conjugate_exists r rw
  obtain ⟨z,gz⟩ := p.make _ _ rm star.2.1
  have xz := (h.symmetric _ _).mpr ((gz.2.2.1 _ rx).mp ((h.symmetric _ _).mp xm))
  have yz := (h.edge_pairing ⟨_,_,_,_,_,_,_,_,gy,gz,cm,p.conj_involutive r s h.no_box star,
    first,second,add⟩).mpr opp
  refine ⟨z,fun _ _ _ => ⟨xz,yz⟩,fun bad => False.elim (bad z xz yz),fun same => ?_⟩
  exact False.elim (nb (((p.row_labels r s h.no_box (p.on_axis rx ho) gy).mp same).2 ▸ ho))

#print axioms horizontal_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
