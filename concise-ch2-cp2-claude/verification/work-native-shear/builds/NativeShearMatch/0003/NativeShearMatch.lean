import NativeShearPin

/-! Coincidence with the compact graph and the simultaneous reconstruction follows from the column dynamics. This also proves the converse to the feedback criterion. -/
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

theorem recorded_volume (s : Start Q e f o) : Agree (Recorded Q e f) (Volume Q e f) := by
  have p := s.1.spine
  have m {x y w z : X} : Relay Q e x y w z ↔ Stretch Q e f x y w z :=
    (relay_iff p).trans (tangent_iff p s.from_contact)
  intro x y z
  have g := generated_area p s.2.1
  constructor
  · rintro ⟨u,v,l,k,t⟩
    exact ⟨u,m.mp l,v,m.mp k,(g _ _ _).mp t⟩
  rintro ⟨u,l,v,k,t⟩
  exact ⟨u,v,m.mpr l,m.mpr k,(g _ _ _).mpr t⟩

theorem recorded_dual (s : Start Q e f o) : Agree (Recorded Q e f) (Dual Q e true) := by
  have p := s.1.spine
  have a := s.from_contact
  have c : Abelian Q e f := (commute_abelian p).mp s.2.1
  exact fun x y z => (recorded_volume s x y z).trans ((signed_equations p a c true).2 x y z)

theorem recorded_edges (s : Start Q e f o) :
    Equivalent Q (KernelEdges (Recorded Q e f)) := by
  have p := s.1.spine
  have c : Abelian Q e f := (commute_abelian p).mp s.2.1
  exact fun x y => (dual_edges p s.from_contact c x y).trans ((recorded_dual s).edges x y).symm

theorem recorded_feedback (s : Start Q e f o) : FeedsBack Q e o (Recorded Q e f) := by
  intro a z _ k row
  have p := s.1.spine
  have c : Abelian Q e f := (commute_abelian p).mp s.2.1
  obtain rfl := (read_unit p s.from_contact c true (recorded_dual s) z).mp ⟨_,row⟩
  exact (recorded_edges s _ _).mpr ⟨_,_,k,row⟩

theorem recorded_build (s : Start Q e f o) : Agree (Recorded Q e f) (Build Q e f o) :=
  fun x y z => (recorded_dual s x y z).trans ((start_iff.mp s).realizes.dual x y z).symm

theorem recorded_table (s : Start Q e f o) : RealizesTable Q e f o (Recorded Q e f) :=
  start_realizes.mpr ⟨s,recorded_build s⟩

theorem table_feedback (h : RealizesTable Q e f o K) : FeedsBack Q e o K := by
  intro a z _ k row
  have p := h.spine
  have c : Abelian Q e f := (commute_abelian p).mp (start_iff.mpr h.presents).2.1
  obtain rfl := (read_unit p h.anchor c true h.dual z).mp ⟨_,row⟩
  exact (h.2 _ _).mpr ⟨_,_,k,row⟩

theorem replays_iff : Replays Q e f o ↔ Start Q e f o := by
  refine ⟨Replays.start,fun s => ?_⟩
  have m := motion_converse s.1.spine
  exact ⟨m.toMotionCore,m.slide,recorded_feedback s⟩

#print axioms recorded_volume
#print axioms recorded_dual
#print axioms recorded_edges
#print axioms recorded_feedback
#print axioms recorded_build
#print axioms recorded_table
#print axioms table_feedback
#print axioms replays_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
