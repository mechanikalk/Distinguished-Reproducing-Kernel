import NativeSignedMeasuresTests

/-! One compact graph recovers both signs, including the places where the negative sign has no reading, the eligible units and all operation graphs. -/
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

def SignedDecoder (Q : X → X → Prop) (e f o : X) (K A : X → X → X → Prop) :=
  Decodes Q e f o K A ∧
  (∀ sign x y q t, SignedRead A sign x y q t ↔ metric Q e sign x y q t) ∧
  (∀ x, (Pointed Q x ↔ MissingDiagonal (NegativeQ A) x ∧ DistinctAxis Q x) ∧
        (Pointed Q x ↔ MissingDiagonal (NegativeT A) x ∧ DistinctAxis Q x)) ∧
  (∀ x y, (∃ q t, SignedRead A false x y q t) ↔ FreePair Q x y) ∧
  (∀ x y t, NegativeT A x y t → (Origin Q t ↔ OppositeContact Q x y))

def SignedState (Q : X → X → Prop) (e f o : X) (K : X → X → X → Prop) :=
  CompleteState Q e f o K ∧
  (∀ sign, Tested Q e f o sign ∧ metric Q e sign o o o e) ∧
  (∀ x y, Determined Q e true x y ∧ (Determined Q e false x y ↔ FreePair Q x y)) ∧
  (∀ x, (MissingDiagonal (quadrance Q e false) x ↔ ContactUnit Q x) ∧
        (MissingDiagonal (spread Q e false) x ↔ ContactUnit Q x)) ∧
  (∀ A, Flow.Channel Q e A → SignedDecoder Q e f o K A)

theorem signed_decode (h : RealizesTable Q e f o K) (v : Flow.Channel Q e A) :
    SignedDecoder Q e f o K A := by
  have b : Pointed Q e := ⟨_,_,h.presents⟩
  refine ⟨read_solution h v,read_signs b v,repivot_reading b v,?_,?_⟩
  · intro x y
    exact (exists_congr fun q => (read_negative b v).1 x y q).trans
      (((projection_domains h.spine h.anchor false x y).1).trans
        (signed_domains h.spine h.anchor x y).2)
  intro x y t w
  exact pole_incidence h.spine h.anchor (((read_negative b v).2 x y t).mp w)

theorem signed_iff : SignedState Q e f o K ↔ RealizesTable Q e f o K := by
  refine ⟨fun h => h.1.2.1,fun h => ?_⟩
  have s := start_iff.mpr h.presents
  exact ⟨complete_iff.mpr h,fun b => ⟨(tested_iff b).mpr s,
      (origin_normal h.spine b).2.2.mpr s.2.2⟩,
    signed_domains h.spine h.anchor,absent_diagonal h.spine h.anchor,fun _ => signed_decode h⟩

theorem signed_build (h : Start Q e f o) : SignedState Q e f o (Build Q e f o) :=
  signed_iff.mpr (start_iff.mp h).realizes

theorem joint_recovery : Joint Q ↔
    ∃ e f o, let K := Build Q e f o
      SignedState Q e f o K ∧ SignedDecoder Q e f o K (quadrance Q e true) ∧
      SignedDecoder Q e f o K (spread Q e true) := by
  constructor
  · intro h
    obtain ⟨_,_,_,t⟩ := has_start.mp (joint_iff.mp h)
    have r := signed_build t
    exact ⟨_,_,_,r,r.2.2.2.2 _ (.inl fun _ _ _ => Iff.rfl),r.2.2.2.2 _ (.inr fun _ _ _ => Iff.rfl)⟩
  rintro ⟨_,_,_,s,_⟩
  exact joint_iff.mpr (has_start.mpr ⟨_,_,_,s.1.1⟩)

#print axioms SignedDecoder
#print axioms SignedState
#print axioms signed_decode
#print axioms signed_iff
#print axioms signed_build
#print axioms joint_recovery
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
