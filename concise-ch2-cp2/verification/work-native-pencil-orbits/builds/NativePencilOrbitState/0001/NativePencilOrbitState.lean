import NativePencilOrbitReturn

/-! Recover the orientation of a table from the existence of a pole. The partner is unique up to pointwise agreement on a fixed drawing. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def OneSide (K : X → X → X → Prop) :=
  ∃ L e f o, Paired K L e f o ∨ Paired L K e f o

def ClosedDrawing (K : X → X → X → Prop) :=
  ∃ e f o b, let Q := TableEdges K
    Drawing Q e f o ∧ Survey Q e f K b ∧ Cover Q e ∧ Settled Q e

theorem one_side_iff : OneSide K ↔ State K := by
  constructor
  · rintro ⟨_,_,_,_,h|h⟩
    · exact h.replay.2.2.2.2.2.2.1
    · exact h.replay.2.2.2.2.2.2.2.1
  · intro k
    obtain ⟨_,_,_,b,m,_,_,a⟩ := (state_iff.mp k).output
    obtain ⟨_,ho⟩ := m.tests.origin
    have d := drawing_iff.mpr ⟨planar_iff.mpr m.plane,ho⟩
    cases b
    · exact ⟨_,_,_,_,.inr (draw_pair d (signed_ratio m.panel (m.bootstrap.clean _) true) a)⟩
    · exact ⟨_,_,_,_,.inl (draw_pair d a (signed_ratio m.panel (m.bootstrap.clean _) false))⟩

theorem compact_state : (∃ e f o, CompactData K e f o) ↔ State K ∧ ¬ Pole K := by
  constructor
  · rintro ⟨_,_,_,k⟩
    have u := k.partner.1.replay.2.2.2.2.2.2
    exact ⟨u.1,u.2.2.1⟩
  · rintro ⟨s,h⟩
    obtain ⟨_,_,_,_,g|g⟩ := one_side_iff.mpr s
    · exact ⟨_,_,_,g.1⟩
    · exact (h g.replay.2.2.2.2.2.2.2.2.2).elim

theorem closed_iff : ClosedDrawing K ↔ RealizedTable K := by
  constructor
  · rintro ⟨_,_,_,_,d,rest⟩
    exact ⟨_,_,_,d.plane,rest⟩
  · rintro ⟨_,_,_,d,rest⟩
    obtain ⟨_,ho⟩ := d.frame.origin
    exact ⟨_,_,_,_,drawing_iff.mpr ⟨d,ho⟩,rest⟩

theorem ClosedDrawing.read (k : ClosedDrawing K) :
    ∃ e f o b, let Q := TableEdges K
      Drawing Q e f o ∧ Recovered Q e f o ∧ TableOrbits K e f ∧
      AreaReplay Q e b K ∧ Readings Q e f (ReadQ K) ∧ Readings Q e f (ReadS K) ∧
      Cover Q e ∧ Settled Q e := by
  obtain ⟨_,_,_,b,d,test,rest⟩ := k
  have m := (planar_iff.mp d.plane).mobile d.spine.origin
  have r := survey_replay m test
  exact ⟨_,_,_,b,d,d.recover,table_orbits m b
    ((survey_iff m.panel (m.bootstrap.clean _) b).mp test),r,d.readings (.inl r.quadrance),
    d.readings (.inr r.spread),rest⟩

#print axioms OneSide
#print axioms ClosedDrawing
#print axioms one_side_iff
#print axioms compact_state
#print axioms closed_iff
#print axioms ClosedDrawing.read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
