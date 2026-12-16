import ReturnSubplaneLeast
import ReturnSubplaneDual
import ReturnSubplaneMeasure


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

/-- A further set of closure tests with the outputs of the recovered
    comparisons and measurements on both sides. -/
def gp_outputs (Q : X → X → Prop) (e : X) (U : X → Prop) : Prop :=
  ∀ {x y}, U x → U y → ∀ (sign : Bool) (z : X),
    Dual Q e sign x y z ∨ Projective.quadrance Q e sign x y z ∨
      Projective.spread Q e sign x y z → U z

theorem gp_grid_outputs (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) :
    gp_outputs R E (fun y => ∃ x, gp_grid Q e f R E F T x y) := by
  rintro u v ⟨x,g⟩ ⟨y,j⟩ sign z (hit|⟨a,p⟩|⟨b,p⟩)
  · have ag : Agree (Dual Q e sign) (Dual Q e sign) := fun _ _ _ => Iff.rfl
    have bg : Agree (Dual R E sign) (Dual R E sign) := fun _ _ _ => Iff.rfl
    obtain ⟨_,_,i⟩ := (gp_labels s t m sign g j ag bg z).mp hit
    exact ⟨_,gp_grid_axis s t m i⟩
  · obtain ⟨_,_,_,i,_⟩ := (gp_metric_range s t m sign g j).mp p
    exact ⟨_,gp_grid_axis s t m i⟩
  obtain ⟨_,_,_,_,i⟩ := (gp_metric_range s t m sign g j).mp p
  exact ⟨_,gp_grid_axis s t m i⟩

/-- The closure in any given frame has a concrete witness which also
    absorbs all four measurement relations and both signed tables. -/
theorem gp_stable (h : rf_law Q e o) (s : Start Q e f o) :
    ∃ U, gp_closed Q e f o U ∧ gp_outputs Q e U ∧
      (∀ x, U x ↔ ∀ V, gp_closed Q e f o V → V x) ∧
      (∀ x, Adjoint Q e f x x → (U x ↔ cb_constructible Q e f o x)) := by
  obtain ⟨_,_,_,_,_,k,t,a,_⟩ := ge_first
  obtain ⟨T,m⟩ := gp_exists k t h s a
  refine ⟨_,gp_grid_closed k t s m,gp_grid_outputs t s m,gp_minimal k t h s a m,?_⟩
  intro x v
  apply Iff.trans _ (gp_fixed_image k t h s a m v)
  constructor
  · rintro ⟨_,g⟩
    exact ⟨_,gp_grid_right t s m g v.1⟩
  rintro ⟨_,l⟩
  exact ⟨_,gp_grid_axis t s m l⟩

/-- Adding both kernels and all defined measurements to the construction
    rules does not enlarge the least closed part. -/
theorem gp_feedback (h : rf_law Q e o) (s : Start Q e f o) (x : X) :
    (∀ U, gp_closed Q e f o U → U x) ↔
      (∀ U, gp_closed Q e f o U → gp_outputs Q e U → U x) := by
  obtain ⟨V,c,d,v,_⟩ := gp_stable h s
  exact ⟨fun h U u _ => h U u,fun a => (v x).mp (a V c d)⟩

#print axioms gp_outputs
#print axioms gp_grid_outputs
#print axioms gp_stable
#print axioms gp_feedback
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
