import NativeFlowFragment
import NativeFlowRange

/-! A certified channel is self-calibrating. A consistent extension
with unchanged contacts cannot change the paired completion. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Projective (metric quadrance spread)
variable {A B : X → X → X → Prop} {q : X}

namespace Fragment
variable (p : Fragment A e f i)
include p

theorem single (u : A x y a) (v : A x y b) : b=a := by
  rcases p.correct with qu|sp
  · obtain ⟨t,m⟩ := qu u
    exact ((p.panel.measurements.unique true x y a t m).1 b).mp (qu v)
  · obtain ⟨q,m⟩ := sp u
    exact ((p.panel.measurements.unique true x y q a m).2 b).mp (sp v)

theorem unique (n : Fragment B u v w) (extend : ∀ x y a, A x y a → B x y a)
    (s : Equivalent (Contact A) (Contact B)) (x y q t : X) :
    Rebuild B x y q t ↔ Rebuild A x y q t := by
  have eq : e=u := by
    obtain ⟨d,nz⟩ := (p.unit e).mpr rfl
    apply (n.unit e).mp
    refine ⟨?_,fun z => nz ((s.origin e).mpr z)⟩
    rcases d with ⟨z,g⟩|m
    · exact .inl ⟨z,extend z z e g⟩
    · obtain ⟨r,j,g⟩ := m.1
      obtain ⟨a,k,miss⟩ := (s r j).mp ⟨e,g,m⟩
      exact .inr (n.single (extend _ _ _ g) k ▸ miss)
  subst u
  exact (n.pair _ _ _ _).trans ((s.metric _ _ _ _ _ _).symm.trans (p.pair _ _ _ _).symm)
end Fragment

theorem Decodes.fragment (d : Decodes Q e A) (p : ReciprocalPanel Q e f i)
    (clean : ∀ x, ¬ Q x x) (a : Channel Q e A) : Fragment A e f i := by
  have s := d.contact
  obtain ⟨q,t,g⟩ := available p clean e e
  refine ⟨s.geometric (geometric_iff.mpr p),?_,?_⟩
  · exact a.elim (fun h => ⟨q,e,(h _ _ _).mpr ⟨t,g⟩⟩) (fun h => ⟨t,e,(h _ _ _).mpr ⟨q,g⟩⟩)
  · rcases a with qu|sp
    · left
      intro x y u k
      obtain ⟨z,r⟩ := (qu _ _ _).mp k
      exact ⟨z,(s.metric _ _ _ _ _ _).mp r⟩
    · right
      intro x y u k
      obtain ⟨z,r⟩ := (sp _ _ _).mp k
      exact ⟨z,(s.metric _ _ _ _ _ _).mp r⟩

theorem channel_recovery (h : Three Q e f i) (r : ReachedStep Q e f i) (a : Channel Q e A) :
    Decodes Q e A ∧ Fragment A e f i ∧
    (IsQuadrance A ↔ Agree A (quadrance Q e true)) ∧ (¬ IsQuadrance A ↔ Agree A (spread Q e true)) := by
  have p := panel_of_three h
  have clean := reached_no_loop h r
  obtain ⟨d,k⟩ := decode p clean (repeatable h r) a
  exact ⟨d,d.fragment p clean a,k⟩

#print axioms Fragment.unique
#print axioms Decodes.fragment
#print axioms channel_recovery
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
