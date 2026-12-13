import NativeContinuityRadius
import NativeContinuitySlice

/-! A simultaneous geometric intersection replaces the limit predicate for a fast live graph. No stream of auxiliary choices is selected. -/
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

/-- The two-step neighborhood of a sample at the reciprocal of
its successor. A point must meet *every* sample, starting at zero. -/
def Intersects (Q : X → X → Prop) (e : X) (U : X → X → Prop) (x : X) :=
  ∀ j, Mark Q e j → ∀ u, U j u →
    ∃ a v, Radius Q e j a ∧ Ball Q e u v a ∧ Ball Q e v x a

theorem intersection_of_end (fast : Flow.FastGraph Q e U) (live : Basis.Live Q e U)
    (h : End Q e U x) : Intersects Q e U x := by
  intro j mj y val
  obtain ⟨a,ra,pa⟩ := radius_exists m mj
  have after : Tail Q e (Later Q e j) := ⟨j,mj,fun _ _ g => g⟩
  obtain ⟨k,mk,jk,test⟩ := take_sample m (both_tails m after (at_end h pa))
  obtain ⟨v,sample⟩ := map_live_term live mk
  exact ⟨a,v,ra,radius_fast m fast mj ra mj mk (now m mj) jk val sample,test v sample⟩

theorem close_three (ht : Positive Q e t) :
    ∃ b, Positive Q e b ∧ ∀ {u v w x}, Radial Q e u → Ball Q e u v b →
      Ball Q e v w b → Ball Q e w x b → Ball Q e u x t := by
  obtain ⟨_,pa,g⟩ := bound_quarter m ht
  obtain ⟨_,pb,h⟩ := bound_quarter m pa
  obtain ⟨o,ho⟩ := m.tests.origin
  obtain ⟨hb,l,r,s⟩ := m.panel.toPanel
  have next {u v : X} (ru : Radial Q e u) (uv : Ball Q e u v _) :=
    (ball_iff m ru pb).mp (ball_reverse m pb uv)
  refine ⟨_,pb,?_⟩
  intro u v w x ru uv vw wx
  obtain ⟨_,ud,d⟩ := next ru uv
  obtain ⟨_,vf,k⟩ := next ud.1 vw
  obtain ⟨_,wc,c⟩ := next vf.1 wx
  have ax {x y z : X} (q : Plus Q e f x y z) := ((m.panel.plus_iff _ _ _).mpr q).2.1
  obtain ⟨_,dk⟩ := l.sum_exists ho (ax ud) (ax vf)
  obtain ⟨_,sum⟩ := l.sum_exists ho dk.1 (ax wc)
  have goal := l.regroup r s hb (l.regroup r s hb ud dk vf) sum wc
  have ct := h c (bound_zero m ho pb) (l.plus_zero (ax wc) ho)
  exact ball_reverse m ht (ball_from m goal (g (h d k dk) ct sum))

theorem end_of_intersection (fast : Flow.FastGraph Q e U) (live : Basis.Live Q e U)
    (h : Intersects Q e U x) : End Q e U x := by
  intro t ht
  obtain ⟨_,pb,g⟩ := close_three m ht
  obtain ⟨j,a,mj,ra,inside⟩ := radius_cofinal m pb
  obtain ⟨v,val⟩ := map_live_term live mj
  obtain ⟨_,w,rb,vw,wx⟩ := h j mj v val
  obtain rfl := radius_unique m mj ra rb
  refine ⟨j,mj,?_⟩
  intro r mr jr u h
  exact g (map_sample_axis m fast mr h)
    (inside (radius_fast m fast mj ra mr mj jr (now m mj) h val)) (inside vw) (inside wx)

theorem intersection_iff (fast : Flow.FastGraph Q e U) (live : Basis.Live Q e U) :
    Intersects Q e U x ↔ End Q e U x :=
  ⟨end_of_intersection m fast live,intersection_of_end m fast live⟩

#print axioms intersection_of_end
#print axioms close_three
#print axioms end_of_intersection
#print axioms intersection_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
