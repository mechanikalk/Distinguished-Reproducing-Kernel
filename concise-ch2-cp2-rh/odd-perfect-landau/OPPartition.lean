import OPWindow

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Split the same scan at each hit. Exactly one running sum advances,
    and the two sums recover the original reading. -/
theorem op_partition (w : rw_marked Q e o f M D P) {T U : X → Prop}
    (test : ∀ x, rc_count Q e o x → U x ∨ ¬ U x)
    (read : CountRead Q e o T n c s) :
    ∃ j u k a, CountRead Q e o (fun x => T x ∧ U x) n j u ∧
      CountRead Q e o (fun x => T x ∧ ¬ U x) n k a ∧ IntrinsicSum Q u a s := by
  refine read (fun n _ s => ∃ j u k a,
    CountRead Q e o (fun x => T x ∧ U x) n j u ∧
    CountRead Q e o (fun x => T x ∧ ¬ U x) n k a ∧ IntrinsicSum Q u a s) ?_ ?_
  · intro x _ t xo _ to'
    exact ⟨o,t,o,o,count_read_start xo am_refl to',count_read_start xo am_refl am_refl,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) t).2⟩
  rintro x y _ q _ t hx ⟨j,u,k,a,left,right,ua⟩ xy step
  rcases step with ⟨ty,_,qt⟩|⟨ny,_,qt⟩
  · have plus := (an_group w).reversible.toProbeSum.total
    rcases test y (rc_succ hx xy) with hit|miss
    · obtain ⟨l,jl⟩ := plus j e
      obtain ⟨v,uv⟩ := plus u y
      exact ⟨l,v,k,a,count_read_next hx left xy (.inl ⟨⟨ty,hit⟩,jl,uv⟩),
        count_read_next hx right xy (.inr ⟨fun p => p.2 hit,am_refl,am_refl⟩),
        an_swap w (az_rotate w (an_swap w ua) uv qt)⟩
    obtain ⟨l,kl⟩ := plus k e
    obtain ⟨v,av⟩ := plus a y
    exact ⟨j,u,l,v,count_read_next hx left xy (.inr ⟨fun p => miss p.2,am_refl,am_refl⟩),
      count_read_next hx right xy (.inl ⟨⟨ty,miss⟩,kl,av⟩),az_rotate w ua av qt⟩
  exact ⟨j,u,k,a,count_read_next hx left xy (.inr ⟨fun p => ny p.1,am_refl,am_refl⟩),
    count_read_next hx right xy (.inr ⟨fun p => ny p.1,am_refl,am_refl⟩),
    (ag_rows w am_refl am_refl qt).mp ua⟩

#print axioms op_partition
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
