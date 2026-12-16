import RowsProgram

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

/-- The reference column fixes the normalization. -/
theorem rows_area_unit (p : Spine Q e f o)
    (mark : ∀ x, Area Q e f f x e → Q x e) : Anchor Q e := by
  have op := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  have ro : Radial Q e o := zero_axis p.origin
  obtain ⟨n,en⟩ := op.solve p.origin re ro
  have ne := op.commute p.origin en
  obtain ⟨rn,_,_,intr⟩ := (p.incidence.projective_plus p.moves _ _ _).mpr ne
  exact ⟨o,n,p.origin,rn,intr,mark n ((area_by_columns p (p.incidence.mark p.origin)
    (p.row_zero rn) (p.times_zero_left ro) (p.unit_left rn) e).mpr ne)⟩

theorem rows_area_shift (p : Spine Q e f o) (cs : Plus Q e f c x y)
    (xn : Plus Q e f x z o) (rc : Radial Q e c) :
    Plus Q e f y e o ↔ Plus Q e f c e z := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨u,ce⟩ := op.sum_exists p.origin rc (.inl rfl)
  obtain ⟨v,xu⟩ := op.sum_exists p.origin (((p.incidence.projective_plus p.moves _ _ _).mpr cs).2.1) ce.1
  have step {b : X} (s : Plus Q e f y e b) : b=v :=
    p.plus_assoc (op.commute p.origin cs) ce s xu
  constructor
  · intro s
    have eq := op.cancel p.origin ((step s).symm ▸ xu : Plus Q e f x u o) xn
    exact eq ▸ ce
  intro cz
  have uz := op.single p.origin ce cz
  have vo := op.single p.origin xu (uz.symm ▸ xn)
  obtain ⟨_,ye⟩ := op.sum_exists p.origin cs.1 (.inl rfl)
  exact ((step ye).trans vo) ▸ ye

/-- For a column with second coordinate one, any area probe
    representing its incidences has first coordinate minus one. -/
theorem rows_area_pin (p : Spine Q e f o) (anc : Anchor Q e)
    (gy : Grid Q e f b e y) (gu : Grid Q e f m i u)
    (test : ∀ x, Q x y → Area Q e f u x e) : Plus Q e f m e o := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨n,en⟩ := op.solve p.origin (.inl rfl) (zero_axis p.origin)
  have rn := ((p.incidence.projective_plus p.moves _ _ _).mpr en).2.1
  obtain ⟨x,gx⟩ := p.incidence.make p.moves (zero_axis p.origin) rn
  obtain ⟨_,bj⟩ := adjoint_exists p gy.1
  have zero := op.commute p.origin (op.plus_zero rn p.origin)
  have value := pair_grid p gx gy bj (adjoint_unit p) (p.times_zero_left bj.1) (p.unit_right rn) zero
  have hit := (pair_hit p value).mpr ((anchor_edge p.incidence p.moves anc rn).mpr ⟨o,p.origin,en⟩)
  obtain ⟨_,mn⟩ := p.product gu.1 rn
  have eq := (area_by_columns p gu gx mn (p.times_zero_right gu.2.1) e).mp (test _ hit)
  obtain rfl := op.single p.origin eq (op.commute p.origin (op.plus_zero (.inl rfl) p.origin))
  exact p.left_dist en (p.unit_right gu.1) mn (p.times_zero_right gu.1)

#print axioms rows_area_unit
#print axioms rows_area_shift
#print axioms rows_area_pin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows
