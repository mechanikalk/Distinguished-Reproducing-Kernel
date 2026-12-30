import OPThreePasses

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

/-- Each step removed from the quotient advances the remainder by
    four. Below seventeen the prime test excludes one and the square
    of three, leaving just five and thirteen. -/
theorem op_small_special (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e m)
    (ll : IntrinsicSum Q l l a) (la : IntrinsicSum Q l a b) (bl : IntrinsicSum Q b l c)
    (ce : IntrinsicSum Q c e g) (gp : IntrinsicSum Q b e p) (hq : CountPrime Q e o q)
    (pe : CongruentCount Q e o l q e) :
    SameRow Q q m ∨ SameRow Q q p ∨ Within Q e o g q := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have el : Smaller Q e o e l := ⟨t,ht,roc_live w hd three,an_swap w four⟩
  obtain ⟨k,x,hk,lk,xe⟩ := (count_class_quotient w hl (roc_live w ht four) (count_one w) el).mp pe
  have advance : ∀ i y s z, rc_count Q e o i → am_mul Q e o l i y →
      IntrinsicSum Q y s q → IntrinsicSum Q l s z →
      SameRow Q q s ∨ ∃ j u, rc_count Q e o j ∧ am_mul Q e o l j u ∧ IntrinsicSum Q u z q := by
    intro i y s z hi li ys ls
    rcases rc_cases hi with io|⟨j,hj,ji⟩
    · have yo := (am_zero w li).mpr (.inr io)
      exact .inl (am_rev ((rc_add_zero w yo).mp (an_swap w ys)))
    obtain ⟨u,_,lj⟩ := cd_mul w hl hj
    exact .inr ⟨j,u,hj,lj,az_rotate w (ag_distrib w ji lj (am_one_right w (cd_axis w hl)) li) ls ys⟩
  obtain ⟨i,y,hi,li,ym⟩ := (advance k x e m hk lk xe five).resolve_left hq.2.2.1
  obtain ⟨n,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  rcases advance i y m n hi li ym (az_rotate w ll five ae) with qm|⟨j,z,hj,lj,zn⟩
  · exact .inl qm
  have qn : ¬ SameRow Q q n := by
    intro same
    obtain ⟨r,_,td⟩ := cd_mul w ht hd
    obtain ⟨s,_,tt⟩ := cd_mul w ht ht
    have ld := ad_right w (an_group w) three (op_four w two three four) am_one_left td
    have rd := bezout_translate w (az_rotate w three two four) ld ll
    have rt := ag_distrib w three td (am_one_right w (cd_axis w ht)) tt
    have sq := am_trans ((an_group w).single rt (az_rotate w rd three ae)) (am_rev same)
    have ne : ¬ SameRow Q t e := fun te => roc_live w (count_one w) two
      (rc_injective w three ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 te)
    exact (hq.2.2.2 t t ht ht (am_move w tt am_refl am_refl sq)).elim ne ne
  obtain ⟨r,u,hr,lr,up⟩ := (advance j z n p hj lj zn (az_rotate w la ae gp)).resolve_left qn
  right
  rcases advance r u p g hr lr up (az_rotate w (an_swap w bl) gp ce) with qp|⟨s,v,hs,ls,vg⟩
  · exact .inl qp
  exact .inr ⟨v,count_mul w hl hs ls,an_swap w vg⟩

#print axioms op_small_special
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
