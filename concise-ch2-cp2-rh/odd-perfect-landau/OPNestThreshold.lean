import OPNestThresholdPush

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

variable {S : X → Prop} {A : X → X → Prop}

/-- Read one cofactor per marked row. Either a mark has the
    unit cofactor, or at most h nonunit rows meet every cofactor
    by divisibility. -/
theorem op_nest_threshold_cases (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o S h v)
    (pick : ∀ p, S p → ∃ q, A p q ∧ rc_count Q e o q)
    (unique : ∀ p p' q r, S p → S p' → SameRow Q p p' → A p q → A p' r → SameRow Q q r) :
    (∃ p q, S p ∧ A p q ∧ SameRow Q q e) ∨
    ∃ B k u, OPRowProduct Q e o B k u ∧ (∀ b, B b → rc_count Q e o b ∧ ¬ SameRow Q b e) ∧
      Within Q e o k h ∧ ∀ p q, S p → A p q → ∃ b, B b ∧ CountDvd Q e o b q := by
  refine prod (fun U i _ =>
    (∀ p, U p → ∃ q, A p q ∧ rc_count Q e o q) →
    (∀ p p' q r, U p → U p' → SameRow Q p p' → A p q → A p' r → SameRow Q q r) →
    (∃ p q, U p ∧ A p q ∧ SameRow Q q e) ∨
    ∃ B k u, OPRowProduct Q e o B k u ∧ (∀ b, B b → rc_count Q e o b ∧ ¬ SameRow Q b e) ∧
      Within Q e o k i ∧ ∀ p q, U p → A p q → ∃ b, B b ∧ CountDvd Q e o b q)
    ?_ ?_ pick unique
  · intro U i _ empty io _ _ _
    have blank : OPRowProduct Q e o U i e := fun _ start _ => start U i e empty io am_refl
    exact .inr ⟨U,i,e,blank,fun p hit => (empty p hit).elim,
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩,
      fun p _ hit => (empty p hit).elim⟩
  intro U V a i j _ _ hit _ drop ih ij _ choose same
  obtain ⟨q,aq,hq⟩ := choose a hit
  rcases hs_row_cases w q e with qe|ne
  · exact .inl ⟨a,q,hit,aq,qe⟩
  have sub : ∀ p, V p → U p := fun p vp => ((drop p).mp vp).1
  rcases ih (fun p vp => choose p (sub p vp))
      (fun p r b c vp vr => same p r b c (sub p vp) (sub r vr)) with
    ⟨p,r,vp,pr,re⟩|⟨B,k,u,part,all,ki,meets⟩
  · exact .inl ⟨p,r,sub p vp,pr,re⟩
  obtain ⟨C,l,x,add,ok,lj,keep,c,hc,cq⟩ := op_nest_threshold_push w part all ki ij hq ne
  refine .inr ⟨C,l,x,add,ok,lj,?_⟩
  intro p r up pr
  rcases hs_row_cases w p a with pa|diff
  · have qr := same a p q r hit up (am_rev pa) aq pr
    exact ⟨c,hc,cd_move w (cd_self w hq) (am_rev cq) qr⟩
  obtain ⟨b,bb,br⟩ := meets p r ((drop p).mpr ⟨up,diff⟩) pr
  exact ⟨b,keep b bb,br⟩

/-- Avoidance of every such family leaves a mark with unit cofactor. -/
theorem op_nest_threshold (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o S h v)
    (pick : ∀ p, S p → ∃ q, A p q ∧ rc_count Q e o q)
    (unique : ∀ p p' q r, S p → S p' → SameRow Q p p' → A p q → A p' r → SameRow Q q r)
    (miss : ∀ (B : X → Prop) k u, OPRowProduct Q e o B k u →
      (∀ b, B b → rc_count Q e o b ∧ ¬ SameRow Q b e) → Within Q e o k h →
      ∃ p q, S p ∧ A p q ∧ ∀ b, B b → ¬ CountDvd Q e o b q) :
    ∃ p q, S p ∧ A p q ∧ SameRow Q q e := by
  refine (op_nest_threshold_cases w prod pick unique).resolve_right ?_
  rintro ⟨B,k,u,part,all,kh,meets⟩
  obtain ⟨p,q,sp,pq,free⟩ := miss B k u part all kh
  obtain ⟨b,bb,bq⟩ := meets p q sp pq
  exact free b bb bq

#print axioms op_nest_threshold_cases
#print axioms op_nest_threshold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
