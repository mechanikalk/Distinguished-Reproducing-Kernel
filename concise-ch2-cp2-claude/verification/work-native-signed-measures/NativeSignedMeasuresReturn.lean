import NativeSignedMeasuresRecovery

/-! Iteration returns the equivalences used to justify each complete reading. Intermediate units can change. -/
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

structure SignedLaws (Q : X → X → Prop) : Prop where
  laws : ReturnLaws Q
  rows : ∀ e f o, WeakSketch Q e f o → (MeetCommute Q ↔ Commute Q)
  diagonal : ∀ e f o sign, WeakSketch Q e f o →
    (DiagonalTest Q e o sign ↔ ContactUnit Q e) ∧
    (quadrance Q e sign o o o ↔ ContactUnit Q e)
  select : ∀ e f o sign, Tested Q e f o sign ↔ Start Q e f o
  result : ∀ e f o K, SignedState Q e f o K ↔ RealizesTable Q e f o K
  exists_signed : ∃ e f o, SignedState Q e f o (Build Q e f o)
  calibrated : ∀ e f o, Start Q e f o → ∀ A, Flow.Channel Q e A →
    SignedDecoder Q e f o (Build Q e f o) A
  boundary : ∀ e f o, Start Q e f o → ∀ x y, Projective.domain Q e false x y ↔ FreePair Q x y

theorem signed_laws : SignedLaws Q ↔ Joint Q := by
  refine ⟨fun h => joint_iff.mpr (laws_iff.mp h.laws),fun h => ?_⟩
  obtain ⟨_,_,_,s,_⟩ := joint_recovery.mp h
  refine ⟨laws_iff.mpr (joint_iff.mp h),fun _ _ _ d => meet_commute_iff d.spine,
    fun _ _ _ b d => ⟨diagonal_test_iff d.spine b,(origin_normal d.spine b).2.1⟩,
    fun _ _ _ => tested_iff,fun _ _ _ _ => signed_iff,⟨_,_,_,s⟩,
    fun _ _ _ t => (signed_build t).2.2.2.2,?_⟩
  intro e f o t
  exact pole_domain t.1.spine (start_iff.mp t).realizes.anchor

theorem signed_repeat :
    Joint Q ↔ ∀ P, Repeats Q P → Equivalent Q P ∧ SignedLaws P := by
  refine (joint_iff.trans repeat_iff).trans (forall_congr' fun _ => imp_congr Iff.rfl ?_)
  exact and_congr Iff.rfl (laws_iff.trans (signed_laws.trans joint_iff).symm)

#print axioms SignedLaws
#print axioms signed_laws
#print axioms signed_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
