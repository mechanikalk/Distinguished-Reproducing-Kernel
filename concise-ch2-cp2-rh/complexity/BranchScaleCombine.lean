import BranchScaleStart

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- Two bounded schedules have a common displacement.
    Its successor controls both operations on the same two schedules. -/
theorem branch_scale_combine (w : rw_marked Q e o f M D P) :
    let combinedBudget := fun (B C : X → X → X → Prop) (n k h : X) =>
      ∃ i j a b, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
        B n i j ∧ C n a b ∧ IntrinsicSum Q i a k ∧ IntrinsicSum Q j b h
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let tower := fun t i n => ∃ x, rpow_at Q e o t i x ∧ rpow_at Q e o t x n
    let productBudget := fun (B C : X → X → X → Prop) (n k h : X) =>
      ∃ i j a b, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
        B n i j ∧ C n a b ∧ am_mul Q e o i a k ∧ am_mul Q e o j b h
    let bounded := fun t (B : X → X → X → Prop) r => rc_count Q e o r ∧
      ∀ i n j y, tower t i n → IntrinsicSum Q i r j → tower t j y →
        ∀ k h, rc_count Q e o k → rc_count Q e o h → B n k h → within y k ∧ within y h
    ∀ t B C r s, IntrinsicSum Q e e t → bounded t B r → bounded t C s →
      ∃ p, bounded t (combinedBudget B C) p ∧ bounded t (productBudget B C) p := by
  intro combinedBudget within tower productBudget bounded
  intro t B C r s two left right
  obtain ⟨q,rs⟩ := (an_group w).reversible.toProbeSum.total r s
  have hq := branch_add w left.1 right.1 rs
  have up := branch_scale_promote w t B r q two left hq (branch_lower w left.1 right.1 rs)
  have down := branch_scale_promote w t C s q two right hq (branch_lower w right.1 left.1 (an_swap w rs))
  obtain ⟨p,qp⟩ := (an_group w).reversible.toProbeSum.total q e
  have meet (i n j : X) (start : tower t i n) (stop : IntrinsicSum Q i p j)
      : ∃ l x, IntrinsicSum Q i q l ∧ tower t l x ∧ IntrinsicSum Q l e j := by
    obtain ⟨_,ix,_⟩ := start
    obtain ⟨l,il⟩ := (an_group w).reversible.toProbeSum.total i q
    obtain ⟨x,lx⟩ := (branch_scale_tower w t two).1 l (branch_add w (rpow_count ix) hq il)
    exact ⟨l,x,il,lx,(rc_add_step w qp il).mp stop⟩
  have hp := rc_succ hq qp
  refine ⟨p,⟨hp,?_⟩,hp,?_⟩
  · rintro i n j y start stop finish k h hk hh ⟨a,b,c,d,ha,hb,hc,hd,ab,cd,ac,bd⟩
    obtain ⟨l,x,il,lx,lj⟩ := meet i n j start stop
    have u := up.2 i n l x start il lx a b ha hb ab
    have v := down.2 i n l x start il lx c d hc hd cd
    have bound := branch_scale_pair w t l x j y two lx finish lj
    exact ⟨(bound a c k u.1 v.1 hk).1 ac,(bound b d h u.2 v.2 hh).1 bd⟩
  rintro i n j y start stop finish k h hk hh ⟨a,b,c,d,ha,hb,hc,hd,ab,cd,ac,bd⟩
  obtain ⟨l,x,il,lx,lj⟩ := meet i n j start stop
  have u := up.2 i n l x start il lx a b ha hb ab
  have v := down.2 i n l x start il lx c d hc hd cd
  have bound := branch_scale_pair w t l x j y two lx finish lj
  exact ⟨(bound a c k u.1 v.1 hk).2 ac,(bound b d h u.2 v.2 hh).2 bd⟩

#print axioms branch_scale_combine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
