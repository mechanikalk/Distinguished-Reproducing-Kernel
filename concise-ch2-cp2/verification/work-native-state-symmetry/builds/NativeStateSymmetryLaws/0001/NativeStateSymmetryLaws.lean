import NativeStateSymmetryRecovery

/-! Reconstruct the implications themselves for each admissible relation. The converse reads a witness of a complete state. -/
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

structure ReturnLaws (Q : X → X → Prop) : Prop where
  exists_state : ∃ e f o, CompleteState Q e f o (Build Q e f o)
  incidence : ∀ e f o, WeakSketch Q e f o ↔ Spine Q e f o
  involution : Turn Q (HalfTurn Q) ∧ ∀ o, Origin Q o → ∀ x y, HalfTurn Q x y ↔ IntrinsicSum Q x y o
  closed : ∀ e f o, Start Q e f o ↔ Presents Q e f o
  stabilize : ∀ e f o K, Start Q e f o → Agree K (Build Q e f o) → CompleteState Q e f o K
  select : ∀ e, Eligible Q e ↔ Pointed Q e
  distinct : ∃ K L D, Solution Q K ∧ Solution Q L ∧ ¬ Agree K L ∧ Corresponds D K L
  single : ∀ K L, Solution Q K → Solution Q L → ∃ D, Corresponds D K L
  marked : ∀ K L, Solution Q K → Solution Q L → (Agree K L ↔ ∀ a, UnitRow K a ↔ UnitRow L a)
  transport : ∀ e f o K P g i j L D, RealizesTable Q e f o K → RealizesTable P g i j L →
    (Corresponds D K L ↔ CoherentMove D Q P e g K L)
  reading : ∀ e f o K A, RealizesTable Q e f o K → Flow.Channel Q e A → Decodes Q e f o K A
  only_origin : ∀ e f o x, Start Q e f o → (Still Q x ↔ x=o)
  no_selector : ∀ e U, Eligible Q e → U e → Invariant Q U → ∃ x, U x ∧ x≠e

theorem laws_iff : ReturnLaws Q ↔ Admissible Q := by
  constructor
  · rintro ⟨⟨_,_,_,t⟩,_⟩
    exact has_start.mpr ⟨_,_,_,t.1⟩
  intro d
  obtain ⟨e,f,o,s⟩ := has_start.mp d
  have p := s.1.spine
  refine ⟨⟨_,_,_,rebuild s⟩,fun _ _ _ => weak_sketch_iff,
    ⟨half_turn p,fun _ hz => ?_⟩,fun _ _ _ => start_iff,
    fun _ _ _ _ t a => complete_iff.mpr (start_realizes.mpr ⟨t,a⟩),
    fun _ => ⟨fun v => eligible_iff.mp ⟨d,v⟩,fun h => (eligible_iff.mpr h).2⟩,
    two_representatives d,fun _ _ => same_incidence,fun _ _ => state_unique,
    fun _ _ _ _ _ _ _ _ _ _ u v => (coherent_iff u v).symm,
    fun _ _ _ _ _ => read_solution,fun _ _ _ _ t => still_iff t.1.spine,
    fun _ _ v => no_invariant_unit (eligible_iff.mp ⟨d,v⟩)⟩
  exact (p.pin hz).symm ▸ half_iff p

#print axioms ReturnLaws
#print axioms laws_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
