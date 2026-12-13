import NativePolarReturnRecovery

/-! Closure of the new tests under repeated reconstruction, including pointwise agreement of the original return graph. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

structure PolarLaws (Q : X → X → Prop) : Prop where
  prior : SignedLaws Q
  axis : ∀ e f o, MotionSketch Q e f o ↔ Spine Q e f o
  slides : ∀ e f o, SlideTest Q e f o ↔ Start Q e f o
  corners : ∀ e f o, CornerTest Q e f o ↔ Start Q e f o
  branches : ∀ e f o, Spine Q e f o →
    (ReflectsTable Q e o ↔ Commute Q ∧ (ContactUnit Q e ∨ Q e e))
  realize : ∀ e f o K, ReturnedState Q e f o K ↔ RealizesTable Q e f o K
  read : ∀ e f o K, ReturnedState Q e f o K → ∀ A, Flow.Channel Q e A →
    RecoversReturn Q e f o K A
  exists_both : ∃ e f o, let K := Build Q e f o
    ReturnedState Q e f o K ∧ RecoversReturn Q e f o K (quadrance Q e true) ∧
      RecoversReturn Q e f o K (spread Q e true)

theorem polar_laws : PolarLaws Q ↔ Reproducing Q :=
  ⟨fun h => reproducing_recovery.mpr h.exists_both,fun h =>
    ⟨signed_laws.mpr (reproducing_iff.mp h),fun _ _ _ => ⟨MotionSketch.spine,motion_converse⟩,
      fun _ _ _ => slide_test_iff,fun _ _ _ => corner_test_iff,fun _ _ _ => return_branches,
      fun _ _ _ _ => returned_iff,fun _ _ _ _ k _ => recover_return (returned_iff.mp k),
      reproducing_recovery.mp h⟩⟩

theorem polar_repeat :
    Reproducing Q ↔ ∀ P, Repeats Q P → Equivalent Q P ∧ PolarLaws P ∧
      ∀ e f o x y, ReturnGraph Q e f o x y ↔ ReturnGraph P e f o x y := by
  refine ⟨fun h P r => ?_,fun h => polar_laws.mp (h Q (fun _ q _ => q)).2.1⟩
  obtain ⟨g,s⟩ := signed_repeat.mp (reproducing_iff.mp h) P r
  exact ⟨g,polar_laws.mpr (reproducing_iff.mpr (signed_laws.mp s)),fun _ _ _ => graph_under g⟩

#print axioms PolarLaws
#print axioms polar_laws
#print axioms polar_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
