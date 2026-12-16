import ReturnExcArithmetic
import ReturnExcPlane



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


/-- The shift and arithmetic on the original names, the measurement
    laws and strict growth all survive decoding at every finite depth. -/
theorem ex_recorded (h : ex_joint Q e o M) (n : Nat) :
    let K := Dual Q e true
    let S := Growth.Stage K n
    let T := Growth.Stage K (n+1)
    fold_record K n (ex_joint Q e o M ∧ tr_mark Q e o M ∧
      (∀ x, (Origin Q x ↔ x=o) ∧ (x=o ∨ ∃ t, Q x t)) ∧
      (∀ x, rb_still Q x ↔ x=o) ∧
      (∀ x y, IntrinsicSum Q e x y ↔ ∃ z, M x z ∧ SameRow Q z y) ∧
      (∀ x y, Radial Q e x → (M x y ↔ Projective.plus Q e e x y)) ∧
      (∀ x y, M x y → ¬ SameRow Q x y) ∧
      Equivalent Q (Links K) ∧ ir_table K ∧ Agree (Seed.Rebuild K) K ∧
      Agree (ReadQ K) (Projective.quadrance Q e true) ∧
      Agree (ReadS K) (Projective.spread Q e true) ∧
      (∀ sign x y q t, Measure Q e sign x y q t ↔ Projective.metric Q e sign x y q t) ∧
      (∀ x y z, S x → S y → S z → (Growth.Seen K T x y z ↔ Growth.Seen K S x y z)) ∧
      (∀ x, Range.Hull K S x → Range.Hull K T x) ∧
      (∃ m z, S m ∧ Growth.Seen K T m m z ∧ ¬ Range.Hull K S z) ∧
      (∀ j : Nat, ∀ P : Prop, fold_record K j P ↔ P)) := by
  obtain ⟨g,c⟩ := ex_reconstruct h
  obtain ⟨_,cl,st,_⟩ := ex_projections h
  have r := ir_reproduce g c
  obtain ⟨q,s⟩ := ir_readings g c
  obtain ⟨keep,grow,fresh⟩ := ir_growth r n
  exact (ir_fold r n _).mpr ⟨h,ex_calibration h,cl,st,ex_add h,
    fun _ _ rx => ex_successor h rx,fun _ _ => ex_free h,
    (ir_read g c).1,r,ir_fixed g c,q,s,ir_measure_direct g c,keep,grow,fresh,ir_fold r⟩

/-- Record the implications as well as the recovered facts. -/
theorem ex_rules (h : ex_joint Q e o M) (n : Nat) :
    fold_record (Dual Q e true) n
      ((∀ (Y : Type) (R : Y → Y → Prop) (a b : Y) (N : Y → Y → Prop),
        ex_joint R a b N ↔ tr_joint R a b N) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (a b : Y) (N : Y → Y → Prop),
        ex_plane R a b N ↔ tr_plane R a b N) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (a b : Y) (N : Y → Y → Prop),
        ex_joint R a b N → Origin R b ∧
          ∀ x y, Radial R a x → (N x y ↔ Projective.plus R a a x y))) := by
  obtain ⟨g,c⟩ := ex_reconstruct h
  exact (ir_fold (ir_reproduce g c) n _).mpr
    ⟨fun _ _ _ _ _ => ex_exact,fun _ _ _ _ _ => ex_plane_iff,
      fun _ _ _ _ _ k => ⟨(ex_projections k).1,fun _ _ rx => ex_successor k rx⟩⟩

#print axioms ex_recorded
#print axioms ex_rules
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
