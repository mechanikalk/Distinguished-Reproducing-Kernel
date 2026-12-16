import RowsDuality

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

/-- The compact program consists of six calls to the intercept graph.
    It is defined on a binary relation without any prior table. -/
def Rebuild (Q : X → X → Prop) (e f o x y z : X) :=
  let I := Intercept Q e f o
  ∃ a n u j s, I x y o e a ∧ I o e a e n ∧ I e e n e u ∧
    I e u o e j ∧ I u j o e s ∧ I s j o e z

theorem rows_rebuild_iff (p : Spine Q e f o) :
    Agree (Rebuild Q e f o) (Dual Q e true) := by
  intro x y z
  refine Iff.trans ?_ (rows_cut_positive p x y z).symm
  constructor
  · rintro ⟨a,n,u,j,s,A,B,C,D,E,F⟩
    exact ⟨a,n,u,A,B,C,j,s,D,E,F⟩
  rintro ⟨a,n,u,A,B,C,j,s,D,E,F⟩
  exact ⟨a,n,u,j,s,A,B,C,D,E,F⟩

/-- The unit is calibrated by preserving a single generated zero.
    The construction uses no assumed normalization or commutativity. -/
theorem rows_rebuild_contact (p : Spine Q e f o)
    (old : ∀ v, Rebuild Q e f o v e o → Q v e) : Anchor Q e := by
  have op := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  have ro : Radial Q e o := zero_axis p.origin
  obtain ⟨v,ev⟩ := op.solve p.origin re ro
  have pair := p.unit_pair (((p.incidence.projective_plus p.moves _ _ _).mpr ev).2.1)
  have t := (p.incidence.projective_times p.moves _ _ _).mpr (p.times_zero_left ro)
  have z : Dual Q e true v e o :=
    ⟨o,⟨v,pair,(p.incidence.projective_plus p.moves _ _ _).mpr ev⟩,o,t,t⟩
  exact ⟨o,v,p.origin,pair.1,((p.incidence.projective_plus p.moves _ _ _).mpr
    (op.commute p.origin ev)).2.2.2,old v ((rows_rebuild_iff p _ _ _).mpr z)⟩

theorem rows_rebuild_return (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (ag : Agree K (Rebuild Q e f o)) : ReturnsAt K e f o := by
  have right := rows_rebuild_iff p
  exact datum_returns_at (regenerate p anc ab
    (fun x y z => (ag x y z).trans (right x y z))
    (L:=Dual Q e false) (fun _ _ _ => Iff.rfl)).1

theorem rows_rebuild_zero (r : ReturnsAt K e f o) :
    let Q := fun x y => K x y o
    Spine Q e f o ∧ Anchor Q e ∧ Abelian Q e f ∧ Agree K (Rebuild Q e f o) := by
  intro Q
  have eq : Equivalent (Links K) Q := fun _ _ => (RayCycle.compact_link r).symm
  have tests := move_tests (links_tests r.datum) eq
  have g := tests.1.geometry
  exact ⟨g.spine,g.anchor,dilation_order g.spine g.anchor tests.2,
    fun x y z => ((Release.geometry r).2.2.2 x y z).trans ((eq.dual _ _ _ _ _).trans
      (rows_rebuild_iff g.spine x y z).symm)⟩

#print axioms Rebuild
#print axioms rows_rebuild_iff
#print axioms rows_rebuild_contact
#print axioms rows_rebuild_return
#print axioms rows_rebuild_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows
