import BInPolesStep

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n q A B h i : X} {C : X → Prop}

/-- One pole per original adjoining, with distinct abscissas. The
    ordered doublings on these poles give 2^i − 1 signed affine
    corners inside C, every one of them a pole. -/
theorem bin_poles (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hq : Whole Q e o q) (eq : BPEven Q e o n q) (reach : BInReach Q e o A B n q)
    (chain : BUChain Q e o A B i C) :
    ∃ F G s t, BInPoles Q e o A B n q i C F G ∧ BVList Q e o A B i F ∧
      BCuList Q e o A B s G ∧ IntrinsicSum Q s e t ∧ rpow_at Q e o n i t ∧
      (∀ x y, F x y → G x y) ∧ (∀ x y, G x y → C x ∧ BPoFamily Q e o A B n q x) := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have poles : BUClosed Q e o A B (BPoFamily Q e o A B n q) :=
    bpo_closed w two prime hA hB hq eq
  refine (chain (fun i C => BUChain Q e o A B i C ∧
    ∃ F G s t, BInPoles Q e o A B n q i C F G ∧ BVList Q e o A B i F ∧
      BCuList Q e o A B s G ∧ IntrinsicSum Q s e t ∧ rpow_at Q e o n i t ∧
      (∀ x y, F x y → G x y) ∧ (∀ x y, G x y → C x ∧ BPoFamily Q e o A B n q x)) ?_ ?_).2
  · intro j jo
    exact ⟨bu_begin jo,fun _ _ => False,fun _ _ => False,o,e,fun _ start _ => start j jo,
      bv_empty jo,bcu_empty am_refl,(grp.reversible.toProbeSum.zero (ra_origin w) e).1,
      (rpow_zero_iff w (cd_axis w prime.1) jo).mpr am_refl,
      fun _ _ bad => bad,fun _ _ bad => bad.elim⟩
  rintro j k H x ⟨path,I,T,s,t,steps,marks,vertices,st,pow,sub,inside⟩ jk live free
  have closed := (bu_closed w path).2
  obtain ⟨z,pole,xz,fresh⟩ := reach.2 H x closed live free
  obtain ⟨b,pt⟩ := pole.1
  obtain ⟨y,by'⟩ := grp.reversible.onto b o
  have yb := an_swap w by'
  have apart : BVFresh Q I z :=
    fun a c hit za => fresh.1 (closed.2.1 a z (inside a c (sub a c hit)).1 (am_rev za))
  obtain ⟨u,ts⟩ := plus t s
  obtain ⟨v,tt⟩ := plus t t
  obtain ⟨U,list,rule⟩ := bcu_double w hA hB mask nh closed pt fresh.1 yb vertices
    (fun a c hit => (inside a c hit).1) st ts
  have side := bin_poles_step w closed poles inside pole fresh rule
  refine ⟨bu_more path jk live free,BVInsert Q I z b,U,u,v,fun R start more =>
    more j k H I T U x z b y (steps R start more) path closed jk live free pt pole.2
      xz fresh yb rule side,bv_insert marks jk pt apart,list,(rc_add_step w st ts).mp tt,
    rpow_succ pow jk ((ri_double w two).mpr tt),?_,?_⟩
  · rintro a c (hit|last)
    · exact (rule a c).mpr (.inl (.inl (sub a c hit)))
    exact (rule a c).mpr (.inl (.inr last))
  intro a c hit
  obtain ⟨pa,prior|⟨_,za,_⟩⟩ := side a c hit
  · exact ⟨bu_old (inside a c prior).1,pa⟩
  exact ⟨bu_nested xz za,pa⟩

#print axioms bin_poles
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
