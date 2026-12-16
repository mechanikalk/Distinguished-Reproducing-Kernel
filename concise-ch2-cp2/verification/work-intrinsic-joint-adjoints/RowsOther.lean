import RowsFold

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

/-- In this order the variable occupies the first slot.
    No commutation of products is used. -/
theorem rows_area_other_order (p : Spine Q e f o) (anc : Anchor Q e) (y : X) :
    ∃ w, ∀ x, Q x y ↔ Area Q e f x w e := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,_,gy⟩ := p.cover y
  obtain ⟨_,aj⟩ := adjoint_exists p gy.1
  obtain ⟨_,bk⟩ := adjoint_exists p gy.2.1
  obtain ⟨_,jn⟩ := op.solve p.origin aj.1 (zero_axis p.origin)
  obtain ⟨w,gw⟩ := p.incidence.make p.moves bk.1
    (((p.incidence.projective_plus p.moves _ _ _).mpr jn).2.1)
  refine ⟨w,?_⟩
  intro x
  obtain ⟨c,d,gx⟩ := p.cover x
  obtain ⟨_,cj⟩ := p.product gx.1 aj.1
  obtain ⟨_,dk⟩ := p.product gx.2.1 bk.1
  obtain ⟨_,cn⟩ := p.product gx.1 gw.2.1
  obtain ⟨_,add⟩ := op.sum_exists p.origin (product_axis cj) (product_axis dk)
  have pair := pair_grid p gx gy aj bk cj dk add
  have neg := p.left_dist jn cj cn (p.times_zero_right gx.1)
  refine (pair_hit p pair).trans ((anchor_edge p.incidence p.moves anc add.1).trans ?_)
  refine Iff.trans ?_ ((rows_area_shift p (op.commute p.origin add) neg (product_axis dk)).trans
    (area_by_columns p gx gw cn dk e).symm)
  exact ⟨fun ⟨_,z,s⟩ => op.commute p.origin (p.pin z ▸ s),
    fun s => ⟨_,p.origin,op.commute p.origin s⟩⟩

#print axioms rows_area_other_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows
