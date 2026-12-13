import NativeStateSymmetryAdmissible
import NativeStateSymmetrySketch

/-! Tests of a binary incidence relation alone. Neither the pivot nor the point making half-turn contact is given as a scalar unit. -/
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

def Admissible (Q : X → X → Prop) :=
  (∃ e f o, WeakSketch Q e f o) ∧ Commute Q ∧ ∃ a, ContactUnit Q a

def Eligible (Q : X → X → Prop) (a : X) := ContactUnit Q a ∧ DistinctAxis Q a

def Solution (Q : X → X → Prop) (K : X → X → X → Prop) :=
  ∃ e f o, RealizesTable Q e f o K

theorem admissible_iff : Admissible Q ↔ ∃ e, Pointed Q e := by
  constructor
  · rintro ⟨⟨_,_,_,s⟩,t⟩
    exact (contact_exists s.spine).mpr t
  · rintro ⟨e,f,o,t⟩
    have p := t.realizes.spine
    exact ⟨⟨e,f,o,weak_sketch_iff.mpr p⟩,(contact_exists p).mp ⟨e,f,o,t⟩⟩

theorem eligible_iff : Admissible Q ∧ Eligible Q e ↔ Pointed Q e := by
  constructor
  · rintro ⟨⟨⟨_,_,_,p⟩,c,_⟩,t⟩
    exact (mark_iff p.spine).mpr ⟨c,t⟩
  · intro h
    obtain ⟨_,_,t⟩ := id h
    exact ⟨admissible_iff.mpr ⟨_,h⟩,((mark_iff t.realizes.spine).mp h).2⟩

theorem solution_iff : Admissible Q ↔ ∃ K, Solution Q K := by
  refine admissible_iff.trans ⟨?_,?_⟩
  · rintro ⟨_,_,_,d⟩
    exact ⟨_,_,_,_,d.realizes⟩
  · rintro ⟨_,_,_,_,k⟩
    exact ⟨_,_,_,k.presents⟩

theorem solution_marks (k : Solution Q K) :
    ∃ e, Eligible Q e ∧ (∀ a, UnitRow K a ↔ a=e) ∧ Agree K (RestoreTable Q e) := by
  obtain ⟨e,f,o,r⟩ := k
  have i := identified r.1
  exact ⟨e,(eligible_iff.mpr ⟨_,_,r.presents⟩).2,fun a => ⟨fun ⟨_,s⟩ => (i.2.1 _ _ s).2,
    fun t => ⟨o,t.symm ▸ i.1⟩⟩,r.restore⟩

theorem select_at (d : Admissible Q) (v : Eligible Q e) :
    Solution Q (RestoreTable Q e) ∧ UnitRow (RestoreTable Q e) e ∧
    ∀ K, Solution Q K → UnitRow K e → Agree K (RestoreTable Q e) := by
  obtain ⟨_,o,t⟩ := pointed_iff.mp (eligible_iff.mp ⟨d,v⟩)
  refine ⟨⟨_,_,_,t⟩,⟨o,(identified t.1).1⟩,?_⟩
  intro K h r
  obtain ⟨_,_,u,b⟩ := solution_marks h
  exact ((u e).mp r).symm ▸ b

#print axioms Admissible
#print axioms Eligible
#print axioms Solution
#print axioms admissible_iff
#print axioms eligible_iff
#print axioms solution_iff
#print axioms solution_marks
#print axioms select_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
