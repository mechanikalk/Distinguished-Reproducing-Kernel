import ReturnFibreProgress


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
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
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {L : X → X → X → Prop}

/-- The compact unit comparison and reciprocal comparison at the
    opposite unit multiply to one. The latter calibrates the same
    unique natural degree by the inverse equation alone. -/
theorem kc_pole (du : Partners K L e f o) (two : Plus (Links K) e f e e t)
    (cell : K e e d) :
    ∃ a z, Plus (Links K) e f e a o ∧ L a e z ∧ Times (Links K) e f d z e ∧
      ∀ n : Nat, (∃ u, Power (Links K) e f t n u ∧ Times (Links K) e f u z e) ↔ n=3 := by
  have r := datum_returns_at du.1
  have p := r.spine
  have op := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨a,ea⟩ := op.solve p.origin re (zero_axis p.origin)
  have minus := (add _ _ _).mpr (add_chain p (op.commute p.origin ea) two
    (op.commute p.origin (op.plus_zero re p.origin)))
  have cube : Cube (Links K) e t d :=
    Range.returned_form r cell ⟨e,p.unit_pair re,(add _ _ _).mpr two⟩
  have nt := norm_sum_live p (unit_square p) (unit_square p) p.unit two
  have nd : ¬ Origin (Links K) d := fun zero => nt ((compact_cube_zero p cube).mp zero)
  obtain ⟨_,_,last⟩ := id cube
  obtain ⟨z,_,nz,dz,_⟩ := p.two_sided_inverse (product_axis ((mul _ _ _).mp last)) nd
  refine ⟨a,z,ea,(sd_pair_dual du _ _ _).mpr
    ⟨t,⟨a,p.unit_pair minus.1,minus⟩,d,cube,.inr ((mul _ _ _).mpr dz)⟩,dz,?_⟩
  intro n
  constructor
  · rintro ⟨u,pow,uz⟩
    exact (bn_unit_degree r two cell n).mp (p.cancel_right nz uz dz ▸ pow)
  exact fun eq => ⟨d,(bn_unit_degree r two cell n).mpr eq,dz⟩

#print axioms kc_pole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
