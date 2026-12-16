import RowsOrder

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

/-- A relation specified entirely by contact and oriented area. -/
def AreaDual (Q : X → X → Prop) (e f y u : X) :=
  ∀ x, Q x y ↔ Area Q e f u x e

theorem rows_area_read (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (gy : Grid Q e f a b y) (aj : Adjoint Q e f a j) (bk : Adjoint Q e f b k)
    (kn : Plus Q e f k i o) (gu : Grid Q e f i j u) : AreaDual Q e f y u := by
  intro x
  obtain ⟨c,d,gx⟩ := p.cover x
  obtain ⟨_,cj⟩ := p.product gx.1 aj.1
  obtain ⟨_,dk⟩ := p.product gx.2.1 bk.1
  obtain ⟨_,di⟩ := p.product gx.2.1 gu.1
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,add⟩ := op.sum_exists p.origin (product_axis cj) (product_axis dk)
  have pair := pair_grid p gx gy aj bk cj dk add
  have neg := p.left_dist kn dk di (p.times_zero_right gx.2.1)
  refine (pair_hit p pair).trans ((anchor_edge p.incidence p.moves anc add.1).trans ?_)
  refine Iff.trans ?_ ((rows_area_shift p add neg (product_axis cj)).trans
    (area_by_columns p gu gx (ab di) (ab cj) e).symm)
  exact ⟨fun ⟨_,z,s⟩ => op.commute p.origin (p.pin z ▸ s),
    fun s => ⟨_,p.origin,op.commute p.origin s⟩⟩

theorem rows_area_full (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f) :
    AreaDual Q e f e f ∧ ∀ y, ∃ u, AreaDual Q e f y u := by
  have op := Seed.moves p.incidence p.moves
  refine ⟨rows_area_read p anc ab (p.row_zero (.inl rfl)) (adjoint_unit p) (adjoint_zero p)
    (op.plus_zero (zero_axis p.origin) p.origin) (p.incidence.mark p.origin),?_⟩
  intro y
  obtain ⟨_,_,gy⟩ := p.cover y
  obtain ⟨_,aj⟩ := adjoint_exists p gy.1
  obtain ⟨_,bk⟩ := adjoint_exists p gy.2.1
  obtain ⟨_,kn⟩ := op.solve p.origin bk.1 (zero_axis p.origin)
  obtain ⟨_,gu⟩ := p.incidence.make p.moves
    (((p.incidence.projective_plus p.moves _ _ _).mpr kn).2.1) aj.1
  exact ⟨_,rows_area_read p anc ab gy aj bk kn gu⟩

theorem rows_area_exact (p : Spine Q e f o) :
    (AreaDual Q e f e f ∧ ∀ y, ∃ u, AreaDual Q e f y u) ↔ Anchor Q e ∧ Abelian Q e f :=
  ⟨fun pair => rows_area_force p pair.2 pair.1 (fun _ _ h => h),
    fun pair => rows_area_full p pair.1 pair.2⟩

/-- The uncalibrated sketch plus one ordered geometric condition.
    No field or ternary table occurs on the right. -/
theorem rows_area_start :
    Start Q e f o ↔ Spine Q e f o ∧ AreaDual Q e f e f ∧ ∀ y, ∃ u, AreaDual Q e f y u := by
  refine dual_tests_start.symm.trans ?_
  constructor
  · rintro ⟨g,j⟩
    have h := g.geometry
    exact ⟨h.spine,rows_area_full h.spine h.anchor (dilation_order h.spine h.anchor j)⟩
  rintro ⟨p,h⟩
  obtain ⟨anc,ab⟩ := (rows_area_exact p).mp h
  exact ⟨plane_tests (spine_geometry p anc),(dilation_abelian p anc).mpr ab⟩

#print axioms AreaDual
#print axioms rows_area_read
#print axioms rows_area_full
#print axioms rows_area_exact
#print axioms rows_area_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows
