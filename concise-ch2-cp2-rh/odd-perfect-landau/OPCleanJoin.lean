import OPCleanCharge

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


/-- For c = j+1, combine the two estimates j c a ≤ z and c b ≤ z.
    Multiplication by c clears the two adjacent block lengths. -/
theorem op_clean_join (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (jc : IntrinsicSum Q j e c) (jm : am_mul Q e o j c m)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (hz : rc_count Q e o z)
    (ab : IntrinsicSum Q a b i) (ji : am_mul Q e o j i t)
    (ma : am_mul Q e o m a g) (cb : am_mul Q e o c b h)
    (gz : Within Q e o g z) (hz' : Within Q e o h z) : Within Q e o t z := by
  have hc := rc_succ hj jc
  have ht := count_mul w hj (count_add w ha hb ab) ji
  obtain ⟨x,_,jh⟩ := cd_mul w hj (count_mul w hc hb cb)
  obtain ⟨y,_,jz⟩ := cd_mul w hj hz
  obtain ⟨r,_,ct⟩ := cd_mul w hc ht
  obtain ⟨s,_,cz⟩ := cd_mul w hc hz
  have mi := am_compose w (aq_comm w jm (cd_axis w hc)) ji ct
  have sum := ag_distrib w ab ma (am_compose w jm cb jh) mi
  have end' := ad_right w (an_group w) jc jz am_one_left cz
  exact op_limit_cancel w hc (roc_live w hj jc) ht hz ct cz
    (op_limit_add w gz (op_within_mul w hj hz' jh jz) sum (an_swap w end'))

/-- One row of the tail. Charge only the marks whose residual
    contains the square of this particular successor. -/
theorem op_clean_row {F : X} {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hf : rc_count Q e o F)
    (nf : ¬ SameRow Q F o) (df : CountDvd Q e o d F)
    (fk : am_mul Q e o F k u) (uv : Within Q e o u v)
    (four : IntrinsicSum Q d d l) (hk : rc_count Q e o k) (lk : am_mul Q e o l k z)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o) (jc : IntrinsicSum Q j e c)
    (jm : am_mul Q e o j c m) (cc : am_mul Q e o c c s)
    (prod : OPRowProduct Q e o S a y) (ma : am_mul Q e o m a g)
    (all : ∀ p, S p → CountPrime Q e o c ∧ Within Q e o s k ∧
      ∃ q, rc_count Q e o q ∧ OPNestHit Q e o F k v p q ∧ CountDvd Q e o s q) :
    Within Q e o g z := by
  rcases hs_row_cases w a o with ao|na
  · have hd := rc_succ (count_one w) two
    exact ⟨z,count_mul w (count_add w hd hd four) hk lk,
      an_swap w ((rc_add_zero w ((am_zero w ma).mpr (.inr ao))).mpr am_refl)⟩
  obtain ⟨p,sp⟩ := op_crowd_row prod na
  obtain ⟨pc,sk,_⟩ := all p sp
  have hm := count_mul w hj pc.1 jm
  obtain ⟨B,G,i,r,hB,mb,kg,db,mi,rz,ms⟩ := op_clean_charge w two four hj nj hk jc cc sk jm lk
  have ai := op_clean_cost_two w two hf nf df fk uv pc cc ms hm (aq_live w jm nj pc.2.1)
    hB mb kg db prod (fun p sp => (all p sp).2.2)
  exact within_trans w (op_within_mul w hm ai ma mi) rz

#print axioms op_clean_join
#print axioms op_clean_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
