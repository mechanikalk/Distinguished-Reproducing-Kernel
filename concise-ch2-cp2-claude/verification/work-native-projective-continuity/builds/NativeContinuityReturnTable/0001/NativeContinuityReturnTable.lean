import NativeContinuityFeedback

/-! Both readouts recognize all admissible orientations of the same input. The geometric result precedes the comparison with numbered levels. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction Generation
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable (m : Mobile Q e f i)
include m

omit m in
theorem Reproducing.output (k : Reproducing K) :
    ∃ e f b, let Q := TableEdges K
      Planar Q e f ∧ Agree K (Dual Q e b) ∧ Agree K (Recompute K) ∧
      Cover Q e ∧ Filled Q e ∧ Stable Q e ∧
      (∃ j l, Opposite Q e f j l ∧ j≠l ∧ ∀ a, Generator Q e a ↔ a=j ∨ a=l) ∧
      (∀ U, Source Q e U → ∃ x, Intersects Q e U x ∧ ∀ y, Intersects Q e U y → y=x) ∧
      ∀ j, (Generator Q e j ↔ Equator (ReadQ K) j) ∧ (Generator Q e j ↔ Equator (ReadS K) j) ∧
        (Generator Q e j ↔ ∃ S, TableSelected K S ∧ S e j) ∧
        (Generator Q e j → Basis.Intrinsic Q e f j) := by
  obtain ⟨e,f,b,h,c,cov,s⟩ := k
  obtain ⟨_,n⟩ := Direction.plane_iff.mp (planar_iff.mp h)
  have a := (calibration_iff n b).mp c
  have r := recognize n.panel a
  obtain ⟨q,u⟩ := reads r
  refine ⟨e,f,b,h,a,r.again,cov,settled_filled n s,settled_stable n s,
    generator_pair n cov,fun _ => settled_point n s,?_⟩
  exact fun _ => ⟨generator_reading n ((produced_iff n.panel).mp (.inl q)),
    generator_reading n ((produced_iff n.panel).mp (.inr u)),generator_action n b c,
    generator_basis n cov s⟩

omit m in
theorem reproduction_test : Reproducing K ↔
    ∃ e f b, let Q := TableEdges K
      Planar Q e f ∧ Calibration Q e K b ∧ Cover Q e ∧ Filled Q e ∧ PreservesTwo Q e Q := by
  constructor
  · rintro ⟨e,f,b,h,c,cov,s⟩
    obtain ⟨_,n⟩ := Direction.plane_iff.mp (planar_iff.mp h)
    exact ⟨e,f,b,h,c,cov,(feedback_iff n).mp s⟩
  · rintro ⟨e,f,b,h,c,cov,l⟩
    obtain ⟨_,n⟩ := Direction.plane_iff.mp (planar_iff.mp h)
    exact ⟨e,f,b,h,c,cov,(feedback_iff n).mpr l⟩

#print axioms Reproducing.output
#print axioms reproduction_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
