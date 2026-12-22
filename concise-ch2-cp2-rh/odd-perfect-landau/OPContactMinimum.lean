import OPContactPush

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


variable {S : X → Prop}

/-- Either a unit occurs or the least positive count meeting all
    cofactor rows is a product of h distinct least primes. -/
theorem op_contact_minimum (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (prod : OPRowProduct Q e o S h v)
    (pick : ∀ p, S p → ∃ q, OPNestRead Q e o d b p q)
    (apart : ∀ p r q i, S p → S r → OPNestRead Q e o d b p q →
      OPNestRead Q e o d b r i → (¬ SameRow Q p r) → CountCoprime Q e o q i) :
    (∃ p, S p ∧ OPNestRead Q e o d b p e) ∨
    ∃ m B, OPContactMinimum Q e o d b S m ∧ OPRowProduct Q e o B h m ∧
      ∀ c, B c → OPContactFactor Q e o d b S c := by
  refine op_row_induct prod (fun U i _ =>
    (∀ p, U p → ∃ q, OPNestRead Q e o d b p q) →
    (∀ p r q t, U p → U r → OPNestRead Q e o d b p q →
      OPNestRead Q e o d b r t → (¬ SameRow Q p r) → CountCoprime Q e o q t) →
    (∃ p, U p ∧ OPNestRead Q e o d b p e) ∨
    ∃ m B, OPContactMinimum Q e o d b U m ∧ OPRowProduct Q e o B i m ∧
      ∀ c, B c → OPContactFactor Q e o d b U c) ?_ ?_ pick apart
  · intro U i _ empty io _ _ _
    have blank : OPRowProduct Q e o U i e := fun _ start _ => start U i e empty io am_refl
    refine .inr ⟨e,U,⟨count_one w,am_one_live w,fun a _ ua => (empty a ua).elim,?_⟩,
      blank,fun a ua => (empty a ua).elim⟩
    intro z hz nz _
    obtain ⟨k,hk,ke⟩ := (rc_cases hz).resolve_left nz
    exact ⟨k,hk,an_swap w ke⟩
  intro U V p i j _ _ up _ drop _ ih ij _ choose cop
  have sub : ∀ a, V a → U a := fun a va => ((drop a).mp va).1
  rcases ih (fun a va => choose a (sub a va))
      (fun a r q t va vr => cop a r q t (sub a va) (sub r vr)) with
    ⟨a,va,ae⟩|⟨m,B,tail,rows,all⟩
  · exact .inl ⟨a,sub a va,ae⟩
  obtain ⟨q,rd⟩ := choose p up
  obtain ⟨x,a,n,hx,bx,dx,xp,xx,ae,pq⟩ := rd.2.2
  rcases hs_row_cases w q e with qe|ne
  · exact .inl ⟨p,up,rd.1,count_one w,x,a,n,hx,bx,dx,xp,xx,ae,am_move w pq am_refl qe am_refl⟩
  have nq : ¬ SameRow Q q o := fun qo => roc_live w (count_mul w hx hx xx) ae
    ((am_zero w pq).mpr (.inr qo))
  obtain ⟨c,hc,cq,least⟩ := op_contact_least w rd.2.1 nq ne
  have other : ∀ r t, V r → OPNestRead Q e o d b r t → CountCoprime Q e o q t :=
    fun r t vr rt => cop p r q t up (sub r vr) rd rt (fun pr => ((drop r).mp vr).2 (am_rev pr))
  obtain ⟨y,_,cm⟩ := cd_mul w hc.1 tail.1
  obtain ⟨C,prod',factors⟩ := op_contact_insert w up rd drop other hc cq least rows all ij cm
  exact .inr ⟨y,C,op_contact_push w two up rd drop other hc cq least tail cm,prod',factors⟩

theorem op_contact_unique (w : rw_marked Q e o f M D P)
    (left : OPContactMinimum Q e o d b S m) (right : OPContactMinimum Q e o d b S y) :
    SameRow Q m y :=
  count_bound_antisymm w (left.2.2.2 y right.1 right.2.1 right.2.2.1)
    (right.2.2.2 m left.1 left.2.1 left.2.2.1)

#print axioms op_contact_minimum
#print axioms op_contact_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
