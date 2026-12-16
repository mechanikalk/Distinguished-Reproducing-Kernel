import RowsPolarity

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

/-- The probe's second entry necessarily acts on the left as the
    adjoint of the old first entry acts on the right. -/
theorem rows_area_side (p : Spine Q e f o) (anc : Anchor Q e)
    (gy : Grid Q e f b e y) (gu : Grid Q e f m i u) (bj : Adjoint Q e f b j)
    (test : ∀ x, Q x y → Area Q e f u x e) (prod : Times Q e f a j c) :
    Times Q e f i a c := by
  have op := Seed.moves p.incidence p.moves
  have me := rows_area_pin p anc gy gu test
  obtain ⟨n,en⟩ := op.solve p.origin (.inl rfl) (zero_axis p.origin)
  have rn := ((p.incidence.projective_plus p.moves _ _ _).mpr en).2.1
  obtain ⟨s,cs⟩ := op.solve p.origin (product_axis prod) rn
  have rs := ((p.incidence.projective_plus p.moves _ _ _).mpr cs).2.1
  have ra := (product_axes prod).1
  obtain ⟨x,gx⟩ := p.incidence.make p.moves ra rs
  have xy := pair_grid p gx gy bj (adjoint_unit p) prod (p.unit_right rs) cs
  have hit := (pair_hit p xy).mpr ((anchor_edge p.incidence p.moves anc rn).mpr ⟨o,p.origin,en⟩)
  obtain ⟨_,ms⟩ := p.product gu.1 rs
  obtain ⟨_,ia⟩ := p.product gu.2.1 ra
  have ar := (area_by_columns p gu gx ms ia e).mp (test _ hit)
  have neg := p.right_dist (op.commute p.origin me) (p.unit_left rs) ms (p.times_zero_left rs)
  have ce := (rows_area_shift p cs neg (product_axis prod)).mp (op.commute p.origin en)
  exact op.cancel p.origin (op.commute p.origin ar) (op.commute p.origin ce) ▸ ia

/-- Only the columns of height one are needed. Distinct choices of
    the two input rows are tested against the very same area probe. -/
theorem rows_area_commutes (p : Spine Q e f o) (anc : Anchor Q e)
    (cols : ∀ y b, Grid Q e f b e y → ∃ u, ∀ x, Q x y → Area Q e f u x e) :
    Abelian Q e f := by
  intro a j c prod
  obtain ⟨b,jb⟩ := adjoint_exists p (product_axes prod).2
  obtain ⟨y,gy⟩ := p.incidence.make p.moves jb.1 (.inl rfl)
  obtain ⟨u,test⟩ := cols y b gy
  obtain ⟨_,_,gu⟩ := p.cover u
  have reverse {a c : X} := rows_area_side (a:=a) (c:=c) p anc gy gu (jb.reverse p) test
  have eq := p.incidence.rays.single (p.unit_right gu.2.1) (reverse (p.unit_left jb.radial))
  exact eq ▸ reverse prod

/-- Anchor and the order of multiplication are both consequences
    of the same area interpretation of the contact columns. -/
theorem rows_area_force (p : Spine Q e f o) {D : X → X → Prop}
    (total : ∀ y, ∃ u, D y u) (mark : D e f)
    (read : ∀ y u, D y u → ∀ x, Q x y ↔ Area Q e f u x e) :
    Anchor Q e ∧ Abelian Q e f := by
  have anc := rows_area_unit p (fun x => (read _ _ mark x).mpr)
  refine ⟨anc,rows_area_commutes p anc ?_⟩
  intro y _ _
  obtain ⟨u,h⟩ := total y
  exact ⟨u,fun x => (read _ _ h x).mp⟩

#print axioms rows_area_side
#print axioms rows_area_commutes
#print axioms rows_area_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows
