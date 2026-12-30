import OPNestDodgeTwo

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

variable {S B : X → Prop} {A : X → X → Prop}

/-- Each forbidden divisor removes at most two marks. Retain the
    avoidance conditions on the chosen cofactor at every removal. -/
theorem op_nest_dodge (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o S h v)
    (pick : ∀ p, S p → ∃ q, A p q ∧ rc_count Q e o q)
    (thin : ∀ p r s q i j b, S p → S r → S s → A p q → A r i → A s j →
      (¬ SameRow Q p r) → (¬ SameRow Q p s) → (¬ SameRow Q r s) → rc_count Q e o b →
      CountDvd Q e o b q → CountDvd Q e o b i → CountDvd Q e o b j → SameRow Q b e)
    (blocks : OPRowProduct Q e o B k u)
    (all : ∀ b, B b → rc_count Q e o b ∧ ¬ SameRow Q b e)
    (kk : IntrinsicSum Q k k m) (mh : Smaller Q e o m h) :
    ∃ p q, S p ∧ A p q ∧ ∀ b, B b → ¬ CountDvd Q e o b q := by
  refine op_row_induct blocks (fun U k _ => (∀ b, U b → rc_count Q e o b ∧ ¬ SameRow Q b e) →
    ∀ (V : X → Prop) (R : X → X → Prop) h v m, OPRowProduct Q e o V h v →
      (∀ p q, V p → R p q → S p ∧ A p q) → (∀ p, V p → ∃ q, R p q ∧ rc_count Q e o q) →
      IntrinsicSum Q k k m → Smaller Q e o m h →
      ∃ p q, V p ∧ R p q ∧ ∀ b, U b → ¬ CountDvd Q e o b q)
    ?_ ?_ all S A h v m prod (fun _ _ sp pq => ⟨sp,pq⟩) pick kk mh
  · intro U k _ empty ko _ _ V R h v m prod _ pick kk mh
    have hm := count_add w (rc_null ko) (rc_null ko) kk
    have nh : ¬ SameRow Q h o := by
      intro ho
      obtain ⟨g,hg,ng,mg⟩ := mh
      exact ng (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hg)
        ((ag_rows w am_refl am_refl ho).mp mg)).2
    obtain ⟨p,vp⟩ := op_crowd_row prod nh
    obtain ⟨q,pq,_⟩ := pick p vp
    exact ⟨p,q,vp,pq,fun b ub => (empty b ub).elim⟩
  intro U T b l k x y ub hb drop tail ih lk _ all V R h v m prod sub pick kk mh
  have split : ∀ p, V p → (∃ q, R p q ∧ CountDvd Q e o b q) ∨
      ∃ q, (R p q ∧ ¬ CountDvd Q e o b q) ∧ rc_count Q e o q := by
    intro p vp
    obtain ⟨q,pq,hq⟩ := pick p vp
    rcases cd_decide w hb hq with hit|miss
    · exact .inl ⟨q,pq,hit⟩
    exact .inr ⟨q,⟨pq,miss⟩,hq⟩
  obtain ⟨C,D',i,j,c,z,ij,first,rest,left,right⟩ := op_crowd_split w prod split
  have bound := op_nest_dodge_two w two first (by
    intro p r s cp cr cs pr ps rs
    obtain ⟨vp,q,pq,bq⟩ := left p cp
    obtain ⟨vr,a,ra,ba⟩ := left r cr
    obtain ⟨vs,n,sn,bn⟩ := left s cs
    obtain ⟨sp,aq⟩ := sub p q vp pq
    obtain ⟨sr,ar⟩ := sub r a vr ra
    obtain ⟨ss,as'⟩ := sub s n vs sn
    exact (all b ub).2 (thin p r s q a n b sp sr ss aq ar as' pr ps rs hb bq ba bn))
  obtain ⟨g,ll⟩ := (an_group w).reversible.toProbeSum.total l l
  have hl := (op_row_counts w tail).1
  have gd := raq_medial w lk lk ll two kk
  have gj := (op_bound w (op_row_counts w rest).1 (count_add w hl hl ll)).resolve_left
    fun jg => read_no_back w mh (op_limit_add w jg bound (an_swap w ij) gd)
  obtain ⟨p,q,dp,⟨pq,bq⟩,avoid⟩ := ih (fun r tr => all r ((drop r).mp tr).1)
    D' (fun p q => R p q ∧ ¬ CountDvd Q e o b q) j z g rest
    (fun p q dp hit => sub p q (right p dp).1 hit.1) (fun p dp => (right p dp).2) ll gj
  refine ⟨p,q,(right p dp).1,pq,?_⟩
  intro r ur rq
  rcases hs_row_cases w r b with rb|diff
  · exact bq (cd_move w rq rb am_refl)
  exact avoid r ((drop r).mpr ⟨ur,diff⟩) rq

#print axioms op_nest_dodge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
