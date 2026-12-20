import AbcSmoothException
import AbcSmoothTarget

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

variable {F E N R : X}

/-- The support parameter itself is less than the height for every
    entry, since each positive label pays at least one copy of s^k. -/
theorem abc_smooth_strict (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (hc : rc_count Q e o c)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o)
    (ck : rpow_at Q e o c k x) (sk : rpow_at Q e o s k y)
    (jy : am_mul Q e o j y z) (zx : Smaller Q e o z x) : Smaller Q e o s c := by
  obtain ⟨i,hi,ie⟩ := (rc_cases hj).resolve_left nj
  have ej : Within Q e o e j := ⟨i,hi,an_swap w ie⟩
  have yz := abc_mul_mono w (count_one w) (abc_power_count w hs sk)
    ej (abc_within_self w y) am_one_left jy
  exact (abc_order w hc hs).resolve_left fun cs =>
    read_no_back w zx (within_trans w (abc_power_mono w hc hs cs ck sk) yz)

/-- If the actual radical has length at most two, the only possible
    strip has parameter six. No size assumption on the label is used. -/
theorem abc_smooth_last (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : am_mul Q e o d d F) (eight : am_mul Q e o d F E)
    (nine : am_mul Q e o t t N) (six : am_mul Q e o d t R)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hit : AbcSmoothEntry Q e o s k l a b j) :
    ∃ c n r i, AbcPoint Q e o a b c n r ∧ CountLength Q e o r i ∧
      CountDvd Q e o r s ∧ Smaller Q e o s c ∧
        (Within Q e o i d → SameRow Q s R ∧ SameRow Q r R ∧ SameRow Q c N ∧
          ((SameRow Q a e ∧ SameRow Q b E) ∨ (SameRow Q b e ∧ SameRow Q a E))) := by
  obtain ⟨sa,sb,cop,hj,nj,c,x,y,z,v,sum,sc,ck,sk,_,jy,vx,_⟩ := hit
  obtain ⟨n,r,point,rs⟩ := abc_smooth_point w hs sa sb cop sum sc
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨i,len⟩ := tally_exists w (length_weight w) hr nr
  have lt := abc_smooth_strict w hs hc hj nj ck sk jy vx
  have fail := abc_smooth_above w hr hc (divisor_within w hr ns rs) lt
  refine ⟨c,n,r,i,point,len,rs,lt,?_⟩
  intro few
  obtain ⟨rR,cN,order⟩ := abc_smooth_exception w two three four eight nine six point len few fail
  refine ⟨?_,rR,cN,order⟩
  obtain ⟨q,hq,rq⟩ := rs
  have nq : ¬ SameRow Q q o := fun qo => ns ((am_zero w rq).mpr (.inr qo))
  obtain ⟨u,hu,ue⟩ := (rc_cases hq).resolve_left nq
  have eq : Within Q e o e q := ⟨u,hu,an_swap w ue⟩
  rcases abc_order w hq (count_one w) with qe|less
  · exact am_trans (am_congr w rq (am_one_right w (cd_axis w hr)) am_refl
      (count_bound_antisymm w qe eq)) rR
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have tF := abc_occurrence_succ w (show Smaller Q e o d F from
    ⟨d,hd,roc_live w (count_one w) two,(ri_double w two).mp four⟩) three
  obtain ⟨b',_,dr⟩ := cd_mul w hd hr
  have Ft := am_compose w four six (am_move w dr am_refl rR am_refl)
  have cb := abc_mul_mono w ht ht tF (abc_within_self w t)
    (am_move w nine am_refl am_refl (am_rev cN)) Ft
  have bs := abc_mul_mono w hd hr (abc_occurrence_succ w less two)
    (abc_within_self w r) dr (aq_comm w rq (cd_axis w hq))
  exact (read_no_back w lt (within_trans w cb bs)).elim

#print axioms abc_smooth_strict
#print axioms abc_smooth_last
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
