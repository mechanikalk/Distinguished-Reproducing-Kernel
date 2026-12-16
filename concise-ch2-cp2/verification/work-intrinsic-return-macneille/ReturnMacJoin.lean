import ReturnMacProfile
import ReturnMacReal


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

/-- A bounded, inhabited family of states has a least upper state
    without selecting point representatives for any of its members. -/
theorem mc_join (s : Start Q e f o) (A : (X → Prop) → Prop)
    (states : ∀ U, A U → mc_state Q e f U) (pop : ∃ U, A U)
    (bound : ∃ b, Adjoint Q e f b b ∧ ∀ U, A U → ∀ x, U x → NormBelow Q e f x b) :
    ∃ V, mc_state Q e f V ∧ (∀ U, A U → ∀ x, U x → V x) ∧
      ∀ W, mc_state Q e f W → (∀ U, A U → ∀ x, U x → W x) → ∀ x, V x → W x := by
  let B := fun x => ∃ U, A U ∧ U x
  have fixed : ∀ x, B x → Adjoint Q e f x x := by
    rintro x ⟨U,a,u⟩
    exact mc_fixed (states U a) u
  obtain ⟨U,a⟩ := pop
  obtain ⟨x,u⟩ := (states U a).1
  obtain ⟨b,fb,ub⟩ := bound
  have up : lub_upper Q e f B b := by
    refine ⟨fb,?_⟩
    rintro y ⟨V,v,vy⟩
    exact ub V v y vy
  refine ⟨_,mc_close s fixed ⟨x,U,a,u⟩ ⟨b,up⟩,
    fun V v y vy => mc_in (mc_fixed (states V v) vy) ⟨V,v,vy⟩,?_⟩
  intro W w above y hy
  apply (w.2.2 y).mpr
  refine ⟨hy.1,?_⟩
  intro z wz
  apply hy.2 z
  refine ⟨wz.1,?_⟩
  rintro t ⟨V,v,vt⟩
  exact wz.2 t (above V v t vt)

/-- The extra logical cost occurs on insisting that each state
    be a point of the original line. -/
theorem mc_all_points (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) :
    (∀ U, mc_pos (Links K) e f o U → mc_real (Links K) e f U) ↔
      rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P) := by
  apply Iff.trans _ (rv_native_split h s r)
  constructor
  · intro points A bound
    obtain ⟨U,u,_,_,test⟩ := mc_history s r bound
    exact test.mpr (points U u)
  intro all U u
  obtain ⟨a,ua,least⟩ := (rv_closed_iff h s r).mp all U
    (fun _ ux => mc_fixed u.1 ux) u.1.1 u.1.2.1
  refine ⟨a,ua.1,fun x => ⟨ua.2 x,?_⟩⟩
  intro xa
  exact (u.1.2.2 x).mpr ⟨mc_left s ua.1 xa,
    fun b ub => norm_trans s.1.spine s.from_contact xa (least b ub)⟩

#print axioms mc_join
#print axioms mc_all_points
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
