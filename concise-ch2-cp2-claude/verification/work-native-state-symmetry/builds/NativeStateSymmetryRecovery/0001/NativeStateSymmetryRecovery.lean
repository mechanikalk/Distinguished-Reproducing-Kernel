import NativeStateSymmetryDecoder

/-! Every successful presentation closes under reading either metric, followed by reconstruction of the full compact table, the markings and its dual partner. -/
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

def CompleteState (Q : X → X → Prop) (e f o : X) (K : X → X → X → Prop) :=
  Start Q e f o ∧ RealizesTable Q e f o K ∧ ReturnsAll K ∧
  (∃ L, Polar.Closure K L e f o ∧ ∀ B, Polar.Closure K B e f o → Agree B L) ∧
  (∀ x y, ∃ q t, Projective.metric Q e true x y q t ∧
      ∀ u v, Projective.metric Q e true x y u v → u=q ∧ v=t) ∧
  Decodes Q e f o K (Projective.quadrance Q e true) ∧
  Decodes Q e f o K (Projective.spread Q e true)

theorem complete_iff : CompleteState Q e f o K ↔ RealizesTable Q e f o K := by
  refine ⟨fun h => h.2.1,fun h => ?_⟩
  exact ⟨start_iff.mpr h.presents,h,(raw_solution.mp ⟨_,_,_,h⟩).1,
    Polar.bootstrap.mp h.1,fun x y => metric_value h.spine h.anchor x y,
    read_solution h (.inl fun _ _ _ => Iff.rfl),read_solution h (.inr fun _ _ _ => Iff.rfl)⟩

theorem rebuild (s : Start Q e f o) : CompleteState Q e f o (Build Q e f o) :=
  complete_iff.mpr (start_iff.mp s).realizes

theorem unmarked_iff : Admissible Q ↔
    ∃ e f o, CompleteState Q e f o (Build Q e f o) ∧
      ∀ g i j L, CompleteState Q g i j L → ∃ D, CoherentMove D Q Q e g (Build Q e f o) L := by
  constructor
  · intro h
    obtain ⟨e,f,o,s⟩ := has_start.mp h
    refine ⟨e,f,o,rebuild s,fun _ _ _ _ k => ?_⟩
    exact (equivalent_states (start_iff.mp s).realizes (complete_iff.mp k)).mp
      ⟨_,bridge_identity Q⟩
  · rintro ⟨_,_,_,h,_⟩
    exact has_start.mpr ⟨_,_,_,h.1⟩

#print axioms CompleteState
#print axioms complete_iff
#print axioms rebuild
#print axioms unmarked_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
