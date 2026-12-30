import BZLaw
import BZChange
import BZExtra

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}


variable {g h A B E F G H J N R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- Same order and two distinct outcomes for the negative class.
    All parameters are supplied on the graph of the previous result. -/
def BZResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BYResult Q e o K L ∧ ∀ i, Turn Q e o i →
    ∃ n p q E j k l W u, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧
      IntrinsicSum Q e i p ∧ PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧
      IntrinsicSum Q e n q ∧ hs_cube Q e o n E ∧ am_mul Q e o n n j ∧
      am_mul Q e o q j k ∧ IntrinsicSum Q q q l ∧ IntrinsicSum Q W n o ∧
      (∀ d, rc_count Q e o d → ¬ SameRow Q d o →
        (∃ c a A J, hs_cube Q e o d c ∧ am_mul Q e o a n d ∧
          am_mul Q e o q d A ∧ am_mul Q e o A d J) ∧
        ∀ c a A J, hs_cube Q e o d c → am_mul Q e o a n d →
          am_mul Q e o q d A → am_mul Q e o A d J →
          BYFamily Q e o K L i p n q k d c a ∧ BZLaw Q e o n q d c a A J) ∧
      BYExample Q e o i p n q j u ∧ BHOne Q e o n j E W ∧
      BZLaw Q e o n q e e u q q ∧ BZLaw Q e o n q n E e l k ∧
      BZPair Q e o n e u e n ∧ BZDual Q e o q q e n ∧
      BZPair Q e o n E e e e ∧ BZDual Q e o l k e e ∧
      (¬ BZClass Q e o q q n) ∧ BZClass Q e o l k n ∧
      BZDual Q e o l k W E ∧ (¬ BPSquare Q e o W) ∧ (¬ BZPair Q e o n E e W E) ∧
      (∀ d A J, ¬ SameRow Q d o → am_mul Q e o q d A → am_mul Q e o A d J →
        (BPSquare Q e o d → ¬ BZClass Q e o A J n) ∧
        (BFBy Q e o n d → BZClass Q e o A J n)) ∧
      (∃ C, HVSequence Q e o i p C) ∧
      ∀ C, HVSequence Q e o i p C →
        ∃ z, IntrinsicSum Q q z o ∧ BSDOrderOne Q o C z ∧
          BQExchange Q e o n j E W k C z e e ∧
          ∃ t, IntrinsicSum Q j n t ∧ BMFit Q e o C z e e o j n t n

theorem bz_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BZResult Q e o K L := by
  have old := by_result w kc lc
  refine ⟨old,?_⟩
  intro i hi
  obtain ⟨n,p,q,E,j,k,W,two,prime,ei,hp,pn,en,eight,curve,nn,qj,Wn,gen,family,_,
    ⟨u,small,ex⟩,existsC,laws⟩ := old.2 i hi
  obtain ⟨l,qq⟩ := (an_group w).reversible.toProbeSum.total q q
  have one := count_one w
  have hn := prime.1
  have re := zr_whole w (.inl one)
  have rn := zr_whole w (.inl hn)
  have rq := zr_add w re rn en
  have qe := am_one_right w (zr_axis w rq)
  have qn := aq_comm w ((ri_double w two).mpr qq) (zr_axis w rq)
  have ln := am_compose w qn nn qj
  have first := bz_law w kc lc hi hp pn two en nn qj qq
    (show hs_cube Q e o e e from ⟨e,am_one_left,am_one_left⟩)
    small.2.1 small.2.2.1 small.2.2.2.1 qe qe prime one
  have second := bz_law w kc lc hi hp pn two en nn qj qq eight re (am_one_live w)
    am_one_left qn ln prime hn
  obtain ⟨_,_,_,_,t,jt,first0,first4,fit⟩ := id ex
  have nj := aq_live w nn prime.2.1 prime.2.1
  have pair₁ : BZPair Q e o n e u e n :=
    ⟨e,j,o,q,e,t,n,first4,first0,nj,am_one_left,en⟩
  have jj := (ri_double w two).mp nn
  have qe' := an_swap w (az_rotate w two en jj)
  have nq := (count_prime_three w two (an_swap w en)).2.1
  obtain ⟨_,_,_,_,_,_,pt,_⟩ := bsd_points w kc lc hi hp pn two en curve
  have pair₂ : BZPair Q e o n E e e e :=
    ⟨e,n,e,j,q,j,q,⟨rn,jj,nj,n,j,am_one_left,gen.2.1,am_one_left,am_one_left⟩,
      ⟨re,en,nq,e,q,am_one_left,⟨re,rq,pt⟩,am_one_left,am_one_left⟩,
      prime.2.2.1,am_one_left,qe'⟩
  obtain ⟨_,extra,ns⟩ := bz_extra w two en nn qj qq eight Wn
  have yes : BZClass Q e o l k n :=
    ⟨W,E,n,extra,Wn,prime.2.1,e,⟨e,re,am_one_left⟩,am_one_right w (cd_axis w hn)⟩
  have no := fun candidate => bp_odd_one w prime (bhc_signed (first.2.2.2 candidate))
  refine ⟨n,p,q,E,j,k,l,W,u,two,prime,ei,hp,pn,en,eight,nn,qj,qq,Wn,?_,ex,gen,first,second,
    pair₁,((first.1 e n).mp pair₁).2.1,pair₂,((second.1 e e).mp pair₂).2.1,no,yes,
    extra,ns,fun pair => ns ((second.1 W E).mp pair).2.2,?_,existsC,?_⟩
  · intro d hd nd
    obtain ⟨⟨c,a,cube,an⟩,all⟩ := family d hd nd
    obtain ⟨A,hA,qd⟩ := cd_mul w (count_add w one hn en) hd
    obtain ⟨J,_,Ad⟩ := cd_mul w hA hd
    refine ⟨⟨c,a,A,J,cube,an,qd,Ad⟩,?_⟩
    intro b v G H power vn qd' Gd
    have member := all b v power vn
    exact ⟨member,bz_law w kc lc hi hp pn two en nn qj qq power member.2.1 member.2.2.1
      vn qd' Gd prime hd⟩
  · intro d A J nd qd Ad
    constructor
    · rintro ⟨x,rx,xx⟩ bad
      have nx := fun xo => nd ((am_zero w xx).mpr (.inl xo))
      exact no ((bz_change w rx nx xx am_unit (am_one_right w (am_closed w xx (zr_axis w rx)))
        qe qe qd Ad).mpr bad)
    rintro ⟨h,⟨x,rx,xx⟩,nh⟩
    have nx := fun xo => nd ((am_zero w nh).mpr (.inr ((am_zero w xx).mpr (.inl xo))))
    exact (bz_change w rx nx xx (cd_axis w hn) (aq_comm w nh (am_closed w xx (zr_axis w rx)))
      qn ln qd Ad).mp yes
  intro C seq
  obtain ⟨z,qz,order,change,_⟩ := laws C seq
  have live := am_one_live w
  have az := az_diff_axis w (zr_axis w rq) (am_null w) qz
  exact ⟨z,qz,order,change,t,jt,(fit C seq z e e az am_unit live am_unit live).mpr order⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bz_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BZResult Q e o K L ∧ hs_member K L (BZResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bz_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BZResult
#print axioms bz_result
#print axioms bz_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
