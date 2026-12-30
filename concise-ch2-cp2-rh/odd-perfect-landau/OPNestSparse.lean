import OPNestDodge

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

/-- When a nonunit divisor cannot occur at two distinct marks,
    each exclusion costs at most one mark. -/
theorem op_nest_sparse (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o S h v)
    (pick : ∀ p, S p → ∃ q, A p q ∧ rc_count Q e o q)
    (thin : ∀ p r q i b, S p → S r → A p q → A r i → (¬ SameRow Q p r) →
      rc_count Q e o b → CountDvd Q e o b q → CountDvd Q e o b i → SameRow Q b e)
    (blocks : OPRowProduct Q e o B k u)
    (all : ∀ b, B b → rc_count Q e o b ∧ ¬ SameRow Q b e)
    (mh : Smaller Q e o k h) :
    ∃ p q, S p ∧ A p q ∧ ∀ b, B b → ¬ CountDvd Q e o b q := by
  refine op_row_induct blocks (fun U k _ => (∀ b, U b → rc_count Q e o b ∧ ¬ SameRow Q b e) →
    ∀ (V : X → Prop) (R : X → X → Prop) h v, OPRowProduct Q e o V h v →
      (∀ p q, V p → R p q → S p ∧ A p q) → (∀ p, V p → ∃ q, R p q ∧ rc_count Q e o q) →
      Smaller Q e o k h → ∃ p q, V p ∧ R p q ∧ ∀ b, U b → ¬ CountDvd Q e o b q)
    ?_ ?_ all S A h v prod (fun _ _ sp pq => ⟨sp,pq⟩) pick mh
  · intro U k _ empty ko _ _ V R h v prod _ pick mh
    have nh : ¬ SameRow Q h o := fun ho => read_no_back w mh
      ⟨k,rc_null ko,an_swap w ((rc_add_zero w ho).mpr am_refl)⟩
    obtain ⟨p,vp⟩ := op_crowd_row prod nh
    obtain ⟨q,pq,_⟩ := pick p vp
    exact ⟨p,q,vp,pq,fun b ub => (empty b ub).elim⟩
  intro U T b l k x y ub hb drop tail ih lk _ all V R h v prod sub pick mh
  have split : ∀ p, V p → (∃ q, R p q ∧ CountDvd Q e o b q) ∨
      ∃ q, (R p q ∧ ¬ CountDvd Q e o b q) ∧ rc_count Q e o q := by
    intro p vp
    obtain ⟨q,pq,hq⟩ := pick p vp
    rcases cd_decide w hb hq with hit|miss
    · exact .inl ⟨q,pq,hit⟩
    exact .inr ⟨q,⟨pq,miss⟩,hq⟩
  obtain ⟨C,D',i,j,c,z,ij,first,rest,left,right⟩ := op_crowd_split w prod split
  have bound := op_nest_dodge_one w first (by
    intro p r cp cr pr
    obtain ⟨vp,q,pq,bq⟩ := left p cp
    obtain ⟨vr,a,ra,ba⟩ := left r cr
    obtain ⟨sp,aq⟩ := sub p q vp pq
    obtain ⟨sr,ar⟩ := sub r a vr ra
    exact (all b ub).2 (thin p r q a b sp sr aq ar pr hb bq ba))
  have lj := (op_bound w (op_row_counts w rest).1 (op_row_counts w tail).1).resolve_left
    fun jl => read_no_back w mh (op_limit_add w jl bound (an_swap w ij) lk)
  obtain ⟨p,q,dp,⟨pq,bq⟩,avoid⟩ := ih (fun r tr => all r ((drop r).mp tr).1)
    D' (fun p q => R p q ∧ ¬ CountDvd Q e o b q) j z rest
    (fun p q dp hit => sub p q (right p dp).1 hit.1) (fun p dp => (right p dp).2) lj
  refine ⟨p,q,(right p dp).1,pq,?_⟩
  intro r ur rq
  rcases hs_row_cases w r b with rb|diff
  · exact bq (cd_move w rq rb am_refl)
  exact avoid r ((drop r).mpr ⟨ur,diff⟩) rq

#print axioms op_nest_sparse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
