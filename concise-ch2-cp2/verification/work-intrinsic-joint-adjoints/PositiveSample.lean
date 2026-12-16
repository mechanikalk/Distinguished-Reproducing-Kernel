import PositiveSampleDifference

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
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
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn PolarCode Ordered
open NativeIncidencePlane (Power)

/-- At one sample the two opposite readings either expose a
    moved scalar or have a represented excess over the constant
    pair. Zero excess forces both orientations to read the unit. -/
theorem positive_cell_sample (r : ReturnsAt K e f o) (opp : Plus (Links K) e f e m o)
    (ze : K z e a) (zm : K z m b) (ez : K e z c)
    (ab : Plus (Links K) e f a b d) (two : Plus (Links K) e f e e t)
    (diff : Plus (Links K) e f t h d) :
    (∃ x y u v, K x y u ∧ K y x v ∧ u≠v) ∨
      (SquareValue (Links K) e f h ∧ (h=o → a=e ∧ c=e)) := by
  obtain ⟨p,anc,comm,ag⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  obtain ⟨x,rx,zx,_⟩ := pair_value p z e
  obtain ⟨i,ri,ix,_⟩ := pair_value p e z
  have adj := pair_hermitian p zx ix
  rcases axis_split p rx ri with eq|ne
  · subst i
    obtain ⟨y,ry,zy,_⟩ := pair_value p z m
    obtain ⟨_,s⟩ := op.sum_exists p.origin rx ry
    have neg := ((p.incidence.projective_plus p.moves _ _ _).mpr opp).2.2.2
    obtain rfl := pair_unique p (add_second p neg zx zy s)
      (square_zero_flip p (pair_zero_left p z))
    obtain ⟨_,xu⟩ := op.sum_exists p.origin rx (b:=e) (.inl rfl)
    obtain ⟨_,yv⟩ := op.sum_exists p.origin ry (b:=e) (.inl rfl)
    have ua := extract_cube p zx xu ((ag _ _ _).mp ze)
    have vb := extract_cube p zy yv ((ag _ _ _).mp zm)
    obtain ⟨sh,zero⟩ := positive_sample_norm p anc comm adj s xu yv ua vb ab two diff
    refine .inr ⟨sh,fun hz => ?_⟩
    have xz := zero hz
    have copied := r.1.1 z
    exact ⟨datum_functional r.datum _ _ _ _ ze
        (Range.copy_entry r copied (pair_zero_left p z) (xz ▸ zx)),
      datum_functional r.datum _ _ _ _ ez
        (Range.copy_entry r copied (pair_zero_left p z) (xz ▸ ix))⟩
  exact .inl (positive_sample_move r adj ne)

#print axioms positive_cell_sample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
