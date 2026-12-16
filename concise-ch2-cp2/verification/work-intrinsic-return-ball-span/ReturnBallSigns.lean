import ReturnBallNegative
import ReturnBallPositive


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
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

theorem bs_cube_read (s : Start Q e f o) (d : X) :
    (∃ t, Cube Q e t d) ↔ ∃ t a, Times Q e f t t a ∧ Times Q e f a t d := by
  have mul := s.1.spine.incidence.projective_times s.1.spine.moves
  constructor
  · rintro ⟨t,a,tt,at'⟩
    exact ⟨t,a,(mul _ _ _).mp tt,(mul _ _ _).mp at'⟩
  rintro ⟨t,a,tt,at'⟩
  exact ⟨t,a,(mul _ _ _).mpr tt,(mul _ _ _).mpr at'⟩

/-- For magnitudes above the unit, changing sign does not change
    availability on the open ball. Negative witnesses must use two
    distinct points, while positive ones can be diagonal. -/
theorem bs_signs (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (obs : rf_observe (Links K) e K L)
    (ew : NormLess (Links K) e e w) (neg : Plus (Links K) e f d w o) :
    (bs_open (Links K) L w ↔ ∃ x, K x x w) ∧
    (bs_open (Links K) L d ↔ bs_open (Links K) L w) ∧
    (∀ x, UnitInterior (Links K) x → ¬ L x x d) := by
  have p := s.1.spine
  have oe := lub_unit_positive s
  have ow := norm_strict_left p s.from_contact oe (lub_le s ew)
  have cube := (mc_output h s obs w).1.trans (mc_output h s obs w).2.symm
  have diag := mc_diagonal h s obs (lub_le s ew)
  have same := pm_same_values h r obs w
  have pos : bs_open (Links K) L w ↔ ∃ x, K x x w := by
    constructor
    · rintro ⟨x,y,_,_,hit⟩
      exact diag.mpr (cube.mpr ⟨x,y,hit⟩)
    intro hit
    obtain ⟨x,ix,kx⟩ := same.mp hit
    exact ⟨x,x,ix,ix,kx⟩
  have negtest := bs_negative h s obs (lub_le s ow) neg
  have lift := (bs_cube_read s w).trans ((mc_output h s obs w).1.symm.trans
    (diag.symm.trans pos.symm))
  refine ⟨pos,negtest.trans ⟨fun a => lift.mp a.2,fun b => ⟨ew,lift.mpr b⟩⟩,?_⟩
  intro x ix cell
  obtain ⟨y,ky⟩ := (pm_same_values h r obs d).mpr ⟨x,ix,cell⟩
  have od := lub_nonneg s (Temperature.diagonal r ky).1
  have oo := (Seed.moves p.incidence p.moves).plus_zero (adjoint_zero p).1 p.origin
  exact lub_absurd s ow ((mc_neg_compare s oo ((Seed.moves p.incidence p.moves).commute p.origin neg)).mp od)

theorem bs_two (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (obs : rf_observe (Links K) e K L)
    (two : Plus (Links K) e f e e w) :
    ∃ d, Plus (Links K) e f d w o ∧
      (bs_axis (Links K) e L w ↔ cb_target K e) ∧
      (bs_axis (Links K) e L d ↔ cb_target K e) ∧
      (∀ x, UnitInterior (Links K) x → ¬ L x x d) := by
  have p := s.1.spine
  obtain ⟨d,_,wd⟩ := cx_mirror p ((adjoint_unit p).add p (adjoint_unit p) two two)
  have neg := (Seed.moves p.incidence p.moves).commute p.origin wd
  obtain ⟨a,b,c⟩ := bs_signs h s r obs (hr_raise s two) neg
  have hit := a.trans (mc_two h s r obs two).1.symm
  exact ⟨d,neg,(bs_range h s obs w).1.symm.trans hit,
    (bs_range h s obs d).1.symm.trans (b.trans hit),c⟩

#print axioms bs_cube_read
#print axioms bs_signs
#print axioms bs_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
