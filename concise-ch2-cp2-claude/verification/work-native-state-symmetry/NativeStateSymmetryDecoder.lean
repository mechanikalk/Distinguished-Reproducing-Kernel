import NativeStateSymmetryReadingTest

/-! The reconstructed table satisfies the same input tests on the contact relation read from a single graph. -/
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

def Decodes (Q : X → X → Prop) (e f o : X) (K A : X → X → X → Prop) :=
  ReadsBack A ∧ Agree K (Reconstitute A) ∧ Calculates K e f o A ∧
  Calculates (Residue K) e f o A ∧
  (∀ x y q t, Flow.Rebuild A x y q t ↔ Projective.metric Q e true x y q t) ∧
  Start (Flow.Contact A) e f o ∧ RealizesTable (Flow.Contact A) e f o (Reconstitute A) ∧
  ReturnsAll (Reconstitute A)

theorem read_solution (h : RealizesTable Q e f o K) (v : Flow.Channel Q e A) :
    Decodes Q e f o K A := by
  have a : Pointed Q e := ⟨f,o,h.presents⟩
  have g := (channel_unit a v).1
  obtain ⟨q,t⟩ := h.readings
  have r : Reading K A := v.imp (fun x u z w => (x u z w).trans (q u z w).symm)
    (fun x u z w => (x u z w).trans (t u z w).symm)
  have u := subtable_decode h.1 (L:=K) (fun _ _ _ => id) (fun _ _ => Iff.rfl) r
  have s := (start_iff.mpr h.presents).under g
  have b := (start_iff.mp s).bootstrap (relabel_reading v g)
  have l : RealizesTable (Flow.Contact A) e f o (Reconstitute A) :=
    start_realizes.mpr ⟨s,fun x y z => (b.2.2.1 x y z).symm.trans
      ((start_iff.mp s).realizes.restore x y z).symm⟩
  exact ⟨reads_back_iff.mpr ⟨_,_,a,v⟩,u.1,u.2.1,u.2.2.1,(h.presents.bootstrap v).2.2.2,s,l,
    (raw_solution.mp ⟨_,_,_,l⟩).1⟩

theorem ReadsBack.recovers (h : ReadsBack A) :
    Admissible (Flow.Contact A) ∧
    ∃ e f o, (∀ a, Flow.UnitMark A a ↔ a=e) ∧
      Decodes (Flow.Contact A) e f o (Reconstitute A) A := by
  obtain ⟨e,f,o,_,s,w⟩ := h
  have t := start_iff.mp s
  have v := s.projects.mp w
  have l := (read_solution t.realizes v).2.2.2.2.2.2.1
  exact ⟨has_start.mpr ⟨_,_,_,s⟩,e,f,o,(channel_unit ⟨_,_,t⟩ v).2,read_solution l v⟩

#print axioms Decodes
#print axioms read_solution
#print axioms ReadsBack.recovers
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
