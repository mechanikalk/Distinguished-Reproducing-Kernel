import ReturnResidualMeeting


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

/-- The nontrivial step is identifying the phase of the very
    motion used at the meeting. It works on every input in both forms. -/
theorem rs_operators (r : ReturnsAt K e f o) (m : sc_pair (Links K) M N)
    (d : sc_pair (Links K) D D)
    (xz : M x z) (bz : N b z) (bt : D b t) (ty : D t y) (yx : Links K y x) :
    let p := r.spine
    let neg := polar_code_neg p
    let one := polar_code_one (Links K) e
    Projective.pairing (Links K) e z z e ∧
    ∃ I, ordered_phase p I ∧
      (∀ a b, D a b → ordered_geometry_action p I a b) ∧
      (∀ a b c d h, D a b → D b c → D c d → D d h → SameRow (Links K) a h) ∧
      ∀ v, let B := ordered_boost p v
           let C := ordered_compact p
           let S := fun x => B (B x)
           let A := fun x => C (ordered_scale p I v) (C v x)
           (∀ a, ordered_eq3 (A (S a)) (S (A a)) ∧
              ordered_eq3 (A (A a)) (ordered_act p (neg one) (S (S a)))) ∧
           ∀ sign : Bool, let H := cond sign (joint_positive p) (joint_negative p)
             ∀ a b, polar_code_eq (H (S a) b) (H a (S b)) ∧
               polar_code_eq (H (A a) b) (neg (H a (A b))) := by
  intro p neg one
  obtain ⟨u,zu⟩ := d.1.1 z
  obtain ⟨v,uv⟩ := d.1.1 u
  obtain ⟨i,ei⟩ := d.1.1 e
  have g := (mi_central r).mp d
  have edge := (rs_corner r m d xz bz bt ty zu uv).mp yx
  obtain ⟨I,ph,law,act,four⟩ := contact_central_action r g zu uv edge
  exact ⟨(contact_central_radius r g ei zu uv edge).1,I,ph,act,four,mi_pure r law⟩

#print axioms rs_operators
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
