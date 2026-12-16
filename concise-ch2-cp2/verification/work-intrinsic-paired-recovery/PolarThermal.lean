import RowsEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarThermal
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
open Release RayCycle RowsTurn Temperature
open NativeIncidencePlane (Power)

/-- A represented thermal midpoint supplies a fixed square
    root for this actual diagonal. The point x need not be radial. -/
theorem polar_thermal_diagonal (law : ReturnsAt K e f o)
    (cell : K x x d) (resp : Temperature.Response K e f x 3 2 w) :
    ∃ b, Adjoint (Links K) e f b b ∧ Times (Links K) e f b b d := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨sd,_,nd⟩ := Temperature.diagonal law cell
  have fd := norm_square_fixed p sd
  have nw := responsive law (Nat.le.step (Nat.le.refl)) resp
  obtain ⟨sw,v,u,j,xx,⟨_,⟨_,⟨_,⟨_,rfl⟩,ed⟩,sq⟩,cu⟩,⟨_,⟨_,⟨_,rfl⟩,ew⟩,ww⟩,inv⟩ := resp
  obtain rfl := datum_functional law.datum _ _ _ _ xx cell
  obtain rfl := p.incidence.rays.single ed (p.unit_left fd.1)
  have fw := norm_square_fixed p sw
  obtain rfl := p.incidence.rays.single ew (p.unit_left fw.1)
  obtain ⟨_,ft,tt⟩ := root_ratio p ab inv (p.product_nonzero nw nw ww)
    (adjoint_unit p) (p.unit_left (.inl rfl)) fw ww
  have mul := p.incidence.projective_times p.moves
  exact root_of_cube p ab fd nd ⟨_,(mul _ _ _).mpr sq,(mul _ _ _).mpr cu⟩ ft tt

/-- On the first axis alone the entire family of fixed norm
    roots follows. Only the temperature with indices (3,2) is used. -/
theorem polar_thermal_roots (law : ReturnsAt K e f o)
    (heat : ∀ x, Radial (Links K) e x → ∃ w, Temperature.Response K e f x 3 2 w) :
    FixedRoots (Links K) e f := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  apply roots_of_shift p ab
  intro t a st add
  have fa := norm_square_fixed p (square_sum p anc (unit_square p) st add)
  have na := norm_sum_live p (unit_square p) st p.unit add
  obtain ⟨x,_,adj,mul⟩ := st
  obtain ⟨d,_,k,_⟩ := rises law x
  obtain ⟨w,resp⟩ := heat x adj.radial
  obtain ⟨_,ft,tt⟩ := polar_thermal_diagonal law k resp
  have ca := Range.returned_form law k
    (show Projective.form (Links K) e true x x a from
      ⟨t,line_pair p adj.radial adj mul,(p.incidence.projective_plus p.moves _ _ _).mpr add⟩)
  exact root_of_cube p ab fa na ca ft tt

theorem polar_thermal_phase (law : ReturnsAt K e f o)
    (heat : ∀ x, Radial (Links K) e x → ∃ w, Temperature.Response K e f x 3 2 w)
    (asym : ∃ x y a b, K x y a ∧ K y x b ∧ a≠b) : CentreRoots K := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨_,_,_,_,xy,yx,ne⟩ := asym
  obtain ⟨_,i,j,_,ij,s,ni,_⟩ := direction_of_pair p (Cycle.flip law xy yx) ne
  obtain ⟨w,m⟩ := p.product ij.radial ij.1
  have root := polar_thermal_roots law heat w ⟨_,_,ij,m⟩
  obtain ⟨t,ph⟩ := (normalizable p ab ij s ni m).mpr root
  exact (centre_roots_iff law.source).mpr (phase_tests_iff.mpr
    ⟨law.source.diagonal.tests,t,phase_generator p anc ph⟩)

#print axioms polar_thermal_diagonal
#print axioms polar_thermal_roots
#print axioms polar_thermal_phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarThermal
