import RowsSpanAxes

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

/-- Compare the two ordered pairs against each common radial scale.
    The unknown is the height d above t. A zero slope is assigned
    the origin. Only incidence, the two marks and the origin occur. -/
def Intercept (Q : X → X → Prop) (e f o x y t b d : X) :=
  (b=o ∧ d=o) ∨ (b≠o ∧ ∃ P U, Grid Q e f t d P ∧ Grid Q e f e b U ∧
    ∀ s w v, ProjectiveScale Q e s y w → ProjectiveScale Q e s U v →
      (Q x w ↔ Q P v))

theorem rows_cut_compare (p : Spine Q e f o) (xy : Projective.pairing Q e x y a)
    (uv : Projective.pairing Q e u v c) :
    (∀ s w z, ProjectiveScale Q e s y w → ProjectiveScale Q e s v z →
      (Q x w ↔ Q u z)) ↔ a=c := by
  constructor
  · intro test
    apply p.axis_unique xy.1 uv.1
    intro s rs
    obtain ⟨w,wy⟩ := scale_full p rs y
    obtain ⟨z,zv⟩ := scale_full p rs v
    exact (xy.2 _ _ wy).trans ((test _ _ _ wy zv).trans (uv.2 _ _ zv).symm)
  rintro rfl s w z wy zv
  exact (xy.2 _ _ wy).symm.trans (uv.2 _ _ zv)

theorem rows_cut_build (p : Spine Q e f o) (xy : Projective.pairing Q e x y a)
    (nb : b≠o) (bj : Adjoint Q e f b j) (prod : Times Q e f d j u)
    (sum : Plus Q e f t u a) : Intercept Q e f o x y t b d := by
  have rt := ((p.incidence.projective_plus p.moves _ _ _).mpr sum).1
  obtain ⟨P,g⟩ := p.incidence.make p.moves rt (product_axes prod).1
  obtain ⟨U,hg⟩ := p.incidence.make p.moves (.inl rfl) bj.radial
  have pair := pair_grid p g hg (adjoint_unit p) bj (p.unit_right rt) prod sum
  exact .inr ⟨nb,P,U,g,hg,(rows_cut_compare p xy pair).mpr rfl⟩

theorem rows_cut_read (p : Spine Q e f o) (xy : Projective.pairing Q e x y a)
    (nb : b≠o) (bj : Adjoint Q e f b j) (test : Intercept Q e f o x y t b d) :
    ∃ u, Times Q e f d j u ∧ Plus Q e f t u a := by
  rcases test with bad|⟨_,P,U,g,hg,agree⟩
  · exact (nb bad.1).elim
  obtain ⟨u,mul⟩ := p.product g.2.1 bj.1
  obtain ⟨c,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin g.1 (product_axis mul)
  have pair := pair_grid p g hg (adjoint_unit p) bj (p.unit_right g.1) mul sum
  exact ⟨u,mul,((rows_cut_compare p xy pair).mp agree).symm ▸ sum⟩

#print axioms Intercept
#print axioms rows_cut_compare
#print axioms rows_cut_build
#print axioms rows_cut_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows
