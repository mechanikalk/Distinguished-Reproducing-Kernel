import BJtPass
import BJtReverse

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

theorem bjt_forward (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (ha : Whole Q e o a) (law : BJtLaw Q e o p a F G)
    (thin : BOThin Q e o F) : BOThin Q e o G := by
  obtain ⟨d,hd,box⟩ : ∃ d, rc_count Q e o d ∧ Box Q e o a d := by
    rcases ha with ha|⟨d,hd,da⟩
    · exact ⟨a,ha,be_self w ha⟩
    exact ⟨d,hd,be_neg w da (be_self w hd)⟩
  obtain ⟨s,ds⟩ := (an_group w).reversible.toProbeSum.total d e
  have hs := rc_succ hd ds
  have ns := roc_live w hd ds
  have one := count_one w
  refine (be_after w).mpr ?_
  intro k hk nk
  obtain ⟨l,hl,sk⟩ := cd_mul w hs hk
  obtain ⟨m,_,pl⟩ := cd_mul w hp.1 hl
  have tail := (be_after w).mp thin l hl (aq_live w sk ns nk)
  obtain ⟨b,hb,first⟩ := tail
  obtain ⟨c,hc,second⟩ := be_later w data hp.1 hp.2.1 hl one pl ⟨b,hb,first⟩
  obtain ⟨t,ht,late⟩ := bb_middle_after w hb hc
  refine ⟨t,ht,?_⟩
  intro n z hn nn tn read
  obtain ⟨bn,cn,_⟩ := late n tn
  obtain ⟨x,nx⟩ := (bo_sum_data w (bo_sum_data w data)).1 n hn nn
  obtain ⟨y,ny⟩ := (bk_at_data w data hn).1 p hp.1 hp.2.1
  obtain ⟨_,_,ax,py,eq⟩ := bjt_total w data out hp ha law n x y z hn nn nx ny read
  exact be_reduce w hs ns hk one hn (bo_signed w (bo_sum_data w out) read) sk
    (am_one_right w (cd_axis w hs))
    (be_diff w hl hd one (be_times w box ax (am_one_right w (cd_axis w hd)) (first n x hn nn bn nx))
      (be_factor w hl pl py (second n y hn nn cn ny)) eq ds)

/-- A zero trace gives minus p times a spaced copy. A trace of
    magnitude at least two permits recovery by shrinking the radius.
    This statement does not assume a bound on the input row. -/
theorem bjt_test (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (ha : Whole Q e o a) (law : BJtLaw Q e o p a F G)
    (good : SameRow Q a o ∨ ¬ Box Q e o a e) (hi : rc_count Q e o i) :
    BOFades Q e o G i ↔ BOFades Q e o F i := by
  rcases good with ao|big
  · obtain ⟨q,pq⟩ := (an_group w).reversible.onto p o
    have nq : ¬ SameRow Q q o := fun qo => hp.2.1 ((rc_add_zero w qo).mp pq)
    refine bsl_copy w data out hp.1 hp.2.1 (.inr ⟨p,hp.1,pq⟩) nq ?_ hi
    intro n y z hn nn ny nz
    obtain ⟨x,nx⟩ := data.1 n hn nn
    obtain ⟨u,v,ax,py,add⟩ := law n x y z hn nn nx ny nz
    obtain ⟨t,qy,_⟩ := am_total w (am_star_axis w (whole_real w (.inr ⟨p,hp.1,pq⟩))) y
    have vo := (ag_rows w am_refl am_refl ((am_zero w ax).mpr (.inl ao))).mp (an_swap w add)
    exact am_move w qy am_refl am_refl ((an_group w).cancel
      (ad_right w (an_group w) pq py qy am_zero_left) vo am_refl)
  obtain ⟨H,path⟩ := bo_supply (F:=F) hi
  obtain ⟨I,more,rel⟩ := bjt_walk w data out hp ha law path
  have src := (bo_layer w data path).2
  have dst := (bo_layer w out more).2
  have left := bo_replace w out out (fun n _ _ hn nn => out.2.2 n n _ _ hn nn am_refl) more am_refl
  have right := bo_replace w data data (fun n _ _ hn nn => data.2.2 n n _ _ hn nn am_refl) path am_refl
  exact left.trans (Iff.trans ⟨bjt_reverse w src dst hp ha big (bjt_total w src dst hp ha rel),
    bjt_forward w src dst hp ha rel⟩ right.symm)

#print axioms bjt_forward
#print axioms bjt_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
