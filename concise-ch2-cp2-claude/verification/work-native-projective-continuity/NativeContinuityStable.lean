import NativeContinuityProbe

/-! One constant incidence test forces preservation of every joint scalar operation at every common output. No coverage or existence of endpoints is used. -/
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

theorem stable_at (turn : Basis.Turning Q e f j) (sep : Separated Q e f) : Stable Q e := by
  have v := on_turn m turn
  have param {U x} (h : Common Q e U x) : Flow.Parameter Q e j U x :=
    .inl ((run_intersection m turn).mp h).1
  have sum : PreservesThree Q e (Projective.plus Q e) := by
    intro U V W x y z a b c all
    apply (m.panel.plus_iff _ _ _).mpr
    apply pass_add v turn sep (param a) (param b) (param c)
    intro j mj
    obtain ⟨_,_,_,p,q,r,s⟩ := all j mj
    exact ⟨_,_,_,p,q,r,(m.panel.plus_iff _ _ _).mp s⟩
  refine ⟨fun a b => pass_contact v turn sep (param a) (param b),?_,?_,sum,?_,?_⟩
  · intro U V x y a b all
    apply (m.panel.star_iff _ _).mpr
    apply pass_star v turn sep (identityRelabel Q) rfl (param a) (param b)
    intro j mj
    obtain ⟨_,_,p,q,r⟩ := all j mj
    exact ⟨_,_,p,q,(m.panel.star_iff _ _).mp r⟩
  · intro U V x y a b all
    exact (pass_inverse v turn sep (param a) (param b) all).2.1
  · intro U V W x y z a b c all
    apply sum b c a
    intro j mj
    obtain ⟨_,_,_,p,q,r,s⟩ := all j mj
    exact ⟨_,_,_,q,r,p,s⟩
  · intro U V W x y z a b c all
    apply (m.panel.times_iff _ _ _).mpr
    apply pass_mul v turn sep (param a) (param b) (param c)
    intro j mj
    obtain ⟨_,_,_,p,q,r,s⟩ := all j mj
    exact ⟨_,_,_,p,q,r,(m.panel.times_iff _ _ _).mp s⟩

theorem probe_iff (gj : Generator Q e j) (gk : Generator Q e k) (hit : Q j k) :
    Retains Q e j k ↔ Stable Q e :=
  ⟨fun test => stable_at m ((generator_iff m).mp gj) (separated_of_contact m gj gk hit test),
    fun h => preserves_probe m h.incidence gj gk hit⟩

theorem stable_iff : Stable Q e ↔ PreservesTwo Q e Q := by
  refine ⟨Stable.incidence,fun h => ?_⟩
  have get {U x} (a : Common Q e U x) : Stable Q e := by
    obtain ⟨j,gj,_⟩ := a.1.1
    obtain ⟨_,gk,hit⟩ := probe_pair m gj
    exact (probe_iff m gj gk hit).mp (preserves_probe m h gj gk hit)
  exact ⟨h,fun a b => (get a).star a b,fun a b => (get a).inverse a b,
    fun a b c => (get a).plus a b c,fun a b c => (get a).minus a b c,
    fun a b c => (get a).times a b c⟩

theorem settled_stable (s : Settled Q e) : Stable Q e :=
  (stable_iff m).mpr (fun a b => intersection_contact m s a.1 b.1 a.2 b.2)

#print axioms stable_at
#print axioms probe_iff
#print axioms stable_iff
#print axioms settled_stable
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
