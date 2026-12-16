import ReturnCompletionRadialBatch
import ReturnCompletionNest
import ReturnCompletionAvoid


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

/-- A complete fixed line realizes a compact reading outside any
    sequence of finite batches of fixed values. -/
theorem lub_schedule (h : rf_law Q e o) (s : Start Q e f o) (c : lub_complete Q e f)
    (S : Nat → X → Prop) (fS : ∀ n, Batch (S n))
    (fixed : ∀ n z, S n z → Adjoint Q e f z z) :
    ∃ z, (∃ x, Projective.quadrance Q e true o x z) ∧ ∀ n, ¬ S n z := by
  obtain ⟨z,az,oz,ze,skip⟩ := lub_nest h s c S (fun n => lub_avoid Q e f o (S n))
    (fun n _ _ ax ay xy => lub_avoid_step h s (fS n) (fixed n) ax ay xy)
  exact ⟨z,(lub_radial s).mpr ⟨az,oz,ze⟩,skip⟩

/-- Even when every observation in a batch is a point of the whole plane,
    a sequence of finite batches omits a realized compact quadrance. -/
theorem lub_missed (h : rf_law Q e o) (s : Start Q e f o) (c : lub_complete Q e f)
    (S : Nat → X → Prop) (fS : ∀ n, Batch (S n)) :
    ∃ z, (∃ x, Projective.quadrance Q e true o x z) ∧
      ∀ n x, S n x → ¬ Projective.quadrance Q e true o x z := by
  let B := fun n z => ∃ x, S n x ∧ Projective.quadrance Q e true o x z
  have fixed : ∀ n z, B n z → Adjoint Q e f z z := by
    rintro _ _ ⟨_,_,_,g⟩
    exact (lub_rad_bounds s g).1
  obtain ⟨z,hit,skip⟩ := lub_schedule h s c B (fun n => lub_rad_batch s (fS n)) fixed
  exact ⟨z,hit,fun n x hx q => skip n ⟨x,hx,q⟩⟩

/-- Transport the omitted comparison through a bridge. A point may have
    multiple names on either side. No representative function is needed. -/
theorem lub_bridge_missed (h : rf_law R E O) (s : Start R E F O) (c : lub_complete R E F)
    (d : Bridge Q R T) (a : T o O) (m : ir_carry T K (Projective.quadrance R E true))
    (S : Nat → X → Prop) (fS : ∀ n, Batch (S n)) :
    ∃ z, (∃ x, K o x z) ∧ ∀ n x, S n x → ¬ K o x z := by
  let B := fun n z => ∃ x y, S n x ∧ T x y ∧ Projective.quadrance R E true O y z
  have batch : ∀ n, Batch (B n) := by
    intro n
    apply lub_rad_image d m a (fS n)
    intro x
    obtain ⟨z,t,g,only⟩ := metric_value s.1.spine s.from_contact O x
    exact ⟨z,⟨t,g⟩,fun w ⟨_,j⟩ => (only w _ j).1⟩
  have fixed : ∀ n z, B n z → Adjoint R E F z z := by
    rintro _ _ ⟨_,_,_,_,_,g⟩
    exact (lub_rad_bounds s g).1
  obtain ⟨z,⟨y,hit⟩,skip⟩ := lub_schedule h s c B batch fixed
  obtain ⟨v,vz⟩ := d.right z
  obtain ⟨u,uy⟩ := d.right y
  refine ⟨v,⟨u,(m a uy vz).mpr hit⟩,?_⟩
  intro n x hx eq
  obtain ⟨w,xw⟩ := d.left x
  exact skip n ⟨x,w,hx,xw,(m a xw vz).mp eq⟩

#print axioms lub_schedule
#print axioms lub_missed
#print axioms lub_bridge_missed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
