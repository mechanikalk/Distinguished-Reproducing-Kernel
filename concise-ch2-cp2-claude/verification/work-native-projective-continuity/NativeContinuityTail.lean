import NativeContinuityBall
import NativeContinuitySymmetry

/-! Intersect two tails by adding their first marks. This uses only the internally generated marks. -/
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

variable {R T : X → Prop}

def Tail (Q : X → X → Prop) (e : X) (R : X → Prop) :=
  ∃ j, Mark Q e j ∧ ∀ r, Mark Q e r → Later Q e j r → R r

theorem now (mj : Mark Q e j) : Later Q e j j := by
  obtain ⟨o,ho⟩ := m.tests.origin
  exact ⟨o,.zero ho,(m.panel.plus_iff _ _ _).mpr (m.panel.moves.plus_zero mj.radial ho)⟩

theorem follow (a : Later Q e j k) (b : Later Q e k r) : Later Q e j r := by
  obtain ⟨_,u,ju⟩ := a
  obtain ⟨_,v,kv⟩ := b
  obtain ⟨_,ho⟩ := m.tests.origin
  obtain ⟨_,uv⟩ := m.panel.moves.sum_exists ho u.radial v.radial
  have p := m.panel
  exact ⟨_,p.mark_add u v ((p.plus_iff _ _ _).mpr uv),(p.plus_iff _ _ _).mpr
    (p.moves.regroup p.reflection p.projection p.no_box ((p.plus_iff _ _ _).mp ju)
      uv ((p.plus_iff _ _ _).mp kv))⟩

theorem both_tails (a : Tail Q e R) (b : Tail Q e T) : Tail Q e (fun j => R j ∧ T j) := by
  obtain ⟨j,mj,g⟩ := a
  obtain ⟨k,mk,h⟩ := b
  obtain ⟨_,ho⟩ := m.tests.origin
  have p := m.panel
  obtain ⟨_,sum⟩ := p.moves.sum_exists ho mj.radial mk.radial
  have t := (p.plus_iff _ _ _).mpr sum
  exact ⟨_,p.mark_add mj mk t,fun r mr v => ⟨g r mr (follow m ⟨k,mk,t⟩ v),
    h r mr (follow m ⟨j,mj,(p.plus_iff _ _ _).mpr (p.moves.commute ho sum)⟩ v)⟩⟩

omit m in
theorem tail_map (a : Tail Q e R) (k : ∀ j, Mark Q e j → R j → T j) : Tail Q e T := by
  obtain ⟨_,mark,h⟩ := a
  exact ⟨_,mark,fun j mj g => k j mj (h j mj g)⟩

theorem take_sample (a : Tail Q e R) : ∃ j, Mark Q e j ∧ R j := by
  obtain ⟨j,mj,g⟩ := a
  exact ⟨j,mj,g j mj (now m mj)⟩

omit m in
theorem at_end (h : End Q e U x) (ht : Positive Q e t) :
    Tail Q e (fun j => ∀ a, U j a → Ball Q e a x t) := h t ht

theorem control_end (h : Basis.Control Q e i U x) : End Q e U x := by
  rcases h with run|⟨_,k⟩
  · exact run.1.2.2
  · exact fun _ _ => ⟨e,m.panel.mark_unit,fun j mj _ _ g => .inl ((k j mj _).mp g)⟩

#print axioms now
#print axioms follow
#print axioms both_tails
#print axioms tail_map
#print axioms take_sample
#print axioms at_end
#print axioms control_end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
