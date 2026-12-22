import OPSpacingIdentity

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


/-- An independent measurement of the entire cofactor, including
    multiplicities. A prime test on the cofactor is unnecessary. -/
theorem op_spacing_gcd {A B : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x A) (first : IntrinsicSum Q A e B)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (xh : IntrinsicSum Q x h y) (yh : IntrinsicSum Q y h z)
    (sq : am_mul Q e o h h a) (ae : IntrinsicSum Q a e b) (hb : am_mul Q e o h b r)
    (zz : am_mul Q e o z z c) (ce : IntrinsicSum Q c e s)
    (hq : rc_count Q e o q) (qx : Within Q e o q x) (qb : CountDvd Q e o q B)
    (hp : CountPrime Q e o p) (pq : am_mul Q e o p q s) :
    CountGCD Q e o r s q := by
  have hy := count_add w hx hh xh
  have hz := count_add w hy hh yh
  have hr := count_mul w hh (rc_succ (count_mul w hh hh sq) ae) hb
  obtain ⟨l,zh⟩ := (an_group w).reversible.toProbeSum.total z h
  have hl := count_add w hz hh zh
  have lp := op_spacing_high w hh hy yh zh zz ce hq (within_trans w qx ⟨h,hh,xh⟩) hp.1 pq
  have ny : ¬ SameRow Q y o := fun yo => nx (ro_proper w (roc_nonnegative w hx)
    (roc_nonnegative w hh) ((ag_rows w am_refl am_refl yo).mp xh)).1
  have nl : ¬ SameRow Q l o := fun lo => nh (ro_proper w (roc_nonnegative w hz)
    (roc_nonnegative w hh) ((ag_rows w am_refl am_refl lo).mp zh)).2
  obtain ⟨t,ht,ty⟩ := cd_mul w hh hy
  obtain ⟨u,hu,tl⟩ := cd_mul w ht hl
  obtain ⟨v,_,hs⟩ := cd_mul w hh (rc_succ (count_mul w hz hz zz) ce)
  have sum := op_spacing_identity w hh hy yh zh sq ae hb zz ce ty tl hs
  have qs : CountDvd Q e o q s := ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩
  have qt := (op_gap_product w two hx dx xx first hh xh yh ty zz ce hq qb).mp qs
  have qr := cd_diff w hq hr (cd_trans w qt ⟨l,hl,tl⟩)
    (cd_trans w qs ⟨h,hh,aq_comm w hs (cd_axis w (rc_succ (count_mul w hz hz zz) ce))⟩) (an_swap w sum)
  refine op_cofactor_gcd w hr hq (fun qo => roc_live w (count_mul w hz hz zz) ce
    ((am_zero w pq).mpr (.inr qo))) qr hp.1 (aq_comm w pq (cd_axis w hq)) ?_
  intro i hi ir ip
  obtain ⟨j,hj,ij⟩ := ip
  apply (hp.2.2.2 i j hi hj ij).resolve_right
  intro je
  have pr := cd_move w ir (am_rev (am_congr w ij (am_one_right w (cd_axis w hi)) am_refl je)) am_refl
  have pv : CountDvd Q e o p v := cd_trans w ⟨q,hq,pq⟩ ⟨h,hh,aq_comm w hs (cd_axis w (rc_succ (count_mul w hz hz zz) ce))⟩
  have pt := (count_euclid w hp ht hl tl (cd_diff w hp.1 hu pr pv sum)).resolve_right
    (fixed_small_nonmultiple w hp.1 hp.2.1 hl nl lp)
  have zp := op_limit_strict w hz hp.1 ⟨h,hh,zh⟩ lp
  have ph := (count_euclid w hp hh hy ty pt).resolve_right
    (fixed_small_nonmultiple w hp.1 hp.2.1 hy ny (op_limit_strict w hy hp.1 ⟨h,hh,yh⟩ zp))
  exact fixed_small_nonmultiple w hp.1 hp.2.1 hh nh (op_limit_strict w hh hp.1
    ⟨y,hy,an_swap w yh⟩ zp) ph

#print axioms op_spacing_gcd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
