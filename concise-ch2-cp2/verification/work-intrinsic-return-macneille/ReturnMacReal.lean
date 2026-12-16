import ReturnMacRoot
import ReturnMacSecond
import ReturnMacRange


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

/-- A point of the original self-adjoint line represents the whole cut. -/
def mc_real (Q : X → X → Prop) (e f : X) (U : X → Prop) :=
  ∃ z, Adjoint Q e f z z ∧ ∀ a, U a ↔ mc_point Q e f z a

theorem mc_pos_point (s : Start Q e f o) (od : NormBelow Q e f o d) :
    mc_pos Q e f o (mc_point Q e f d) :=
  ⟨mc_principal s (mc_right s (adjoint_zero s.1.spine) od),od⟩

theorem mc_point_cube (h : rf_law Q e o) (s : Start Q e f o)
    (ox : NormBelow Q e f o x) (xx : Times Q e f x x a) (ax : Times Q e f a x d) :
    mc_cubes Q e f o (mc_point Q e f x) (mc_point Q e f d) :=
  fun _ _ _ oy yy by' => (mc_root_order h s oy ox yy by' xx ax).symm

/-- Root representation is the entire obstruction to a nonnegative
    output occurring. An arbitrary complex preimage also suffices. -/
theorem mc_principal_root (h : rf_law Q e o) (s : Start Q e f o)
    (od : NormBelow Q e f o d) (u : mc_pos Q e f o U)
    (test : mc_cubes Q e f o U (mc_point Q e f d)) :
    mc_real Q e f U ↔ ∃ x a, Times Q e f x x a ∧ Times Q e f a x d := by
  constructor
  · rintro ⟨x,_,same⟩
    have ox : NormBelow Q e f o x := (same o).mp u.2
    obtain ⟨a,b,xx,ax⟩ := mc_root_data s ox
    have cut : mc_cubes Q e f o (mc_point Q e f x) (mc_point Q e f d) :=
      fun y j r oy yy jy => (same y).symm.trans (test y j r oy yy jy)
    exact ⟨x,a,xx,mc_actual_root h s od ox xx ax cut ▸ ax⟩
  rintro ⟨x,a,xx,ax⟩
  obtain ⟨y,j,oy,yy,jy⟩ := mc_abs_cube h s (lub_cone s od) xx ax
  obtain ⟨W,_,_,only⟩ := mc_root h s (mc_pos_point s od)
  have onY := only _ (mc_pos_point s oy) (mc_point_cube h s oy yy jy)
  exact ⟨y,mc_right s (adjoint_zero s.1.spine) oy,
    fun t => (only _ u test t).trans (onY t).symm⟩

theorem mc_output (h : rf_law Q e o) (s : Start Q e f o)
    (obs : rf_observe Q e K L) (d : X) :
    ((∃ x y, K x y d) ↔ ∃ x a, Times Q e f x x a ∧ Times Q e f a x d) ∧
    ((∃ x y, L x y d) ↔ ∃ x a, Times Q e f x x a ∧ Times Q e f a x d) := by
  obtain ⟨k,l⟩ := (rf_seen (rf_forward h).1).mp obs
  exact ⟨(exists_congr fun x => exists_congr fun y => k x y d).trans (mc_ranges s d).1,
    (exists_congr fun x => exists_congr fun y => l x y d).trans (mc_ranges s d).2⟩

#print axioms mc_real
#print axioms mc_pos_point
#print axioms mc_point_cube
#print axioms mc_principal_root
#print axioms mc_output
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
