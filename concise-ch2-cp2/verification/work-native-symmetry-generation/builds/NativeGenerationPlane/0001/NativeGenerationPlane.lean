import NativeGenerationColumn
import NativeGenerationTranspose
import NativeGenerationDilation
import NativeGenerationMeasure

/-! A projective relation produces two readings. Each alone decodes
the same arithmetic and both signed tables. No scalar type is supplied. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

structure Planar (Q : X → X → Prop) (e f : X) : Prop where
  frame : Frame Q e f
  slides : Slides Q
  four : Four Q
  columns : ColumnMaps Q e f
  anchor : Anchor Q e
  transpose : Transpose Q e f
  thin : Thin Q
  sweep : Sweep Q e

theorem planar_iff : Planar Q e f ↔ PlaneData Q e f := by
  apply Iff.trans _ plane_maps_iff.symm
  constructor
  · rintro ⟨h,s,c,d,a,t,l,w⟩
    exact ⟨h,s,c,d,mirror_of_transpose h (h.movements_of_maps w s c d) w a t,l,w⟩
  · rintro ⟨h,s,c,d,r,l,w⟩
    obtain ⟨a,t⟩ := (transpose_iff_thin h (h.movements_of_maps w s c d) w l).mp r
    exact ⟨h,s,c,d,a,t,l,w⟩

theorem Planar.recover (h : Planar Q e f) : Geometry Q e f :=
  (planar_iff.mp h).recover

def Produced (Q : X → X → Prop) (e : X) (A : X → X → X → Prop) :=
  Agree A (Distance Q e true) ∨ Agree A (Angle Q e true)

theorem produced_iff (p : ReciprocalPanel Q e f i) : Produced Q e A ↔ Flow.Channel Q e A := by
  have change (U V : X → X → X → Prop) (h : Agree U V) : Agree A U ↔ Agree A V :=
    ⟨fun a x y z => (a x y z).trans (h x y z),fun a x y z => (a x y z).trans (h x y z).symm⟩
  exact or_congr (change _ _ (distance_iff p true)) (change _ _ (angle_iff p true))

theorem distance : Produced Q e (Distance Q e true) := .inl fun _ _ _ => Iff.rfl
theorem angle : Produced Q e (Angle Q e true) := .inr fun _ _ _ => Iff.rfl

theorem Planar.read (h : Planar Q e f) (a : Produced Q e A) : FromReading Q e A := by
  obtain ⟨_,m⟩ := Direction.plane_iff.mp (planar_iff.mp h)
  exact m.recover ((produced_iff m.panel).mp a)

theorem Planar.bootstrap (h : Planar Q e f) :
    Computation (Distance Q e true) ∧ Computation (Angle Q e true) ∧
    ∀ A, Produced Q e A → Flow.Arithmetic Q e A ∧
      ∀ b, Calibration Q e (Flow.Signed A b) b := by
  refine ⟨(h.read distance).operations,(h.read angle).operations,fun A a => ?_⟩
  obtain ⟨_,m⟩ := Direction.plane_iff.mp (planar_iff.mp h)
  have ar := (h.read a).decoded.arithmetic
  exact ⟨ar,fun b => (calibration_iff m b).mpr (ar.signed b)⟩

#print axioms planar_iff
#print axioms Planar.recover
#print axioms produced_iff
#print axioms Planar.read
#print axioms Planar.bootstrap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
