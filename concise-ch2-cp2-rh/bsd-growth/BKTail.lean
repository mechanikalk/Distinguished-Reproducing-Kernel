import BKBand
import BKTransfer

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- Split the sum over spacings after a. When n=a+d and d≤a,
    all later spacings contribute exactly d, d−1, ... , 1.
    The last two equations give the tail and twice the tail. -/
theorem bk_tail (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (unit : F e e)
    (hn : rc_count Q e o n) (hd : rc_count Q e o d)
    (ha : rc_count Q e o a) (da : Within Q e o d a) (ad : IntrinsicSum Q a d n)
    (dc : IntrinsicSum Q d e c) (dc' : am_mul Q e o d c t)
    (l : BOScan Q e o (BKAt Q e o F n) o a u)
    (r : BOScan Q e o (BKAt Q e o F n) o n v) :
    ∃ z, rc_count Q e o z ∧ IntrinsicSum Q u z v ∧ IntrinsicSum Q z z t := by
  have obs := bk_at_data w data hn
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  refine rc_induct hd (fun j => ∀ a c t u, rc_count Q e o a → Within Q e o j a →
    IntrinsicSum Q a j n → IntrinsicSum Q j e c → am_mul Q e o j c t →
    BOScan Q e o (BKAt Q e o F n) o a u →
      ∃ z, rc_count Q e o z ∧ IntrinsicSum Q u z v ∧ IntrinsicSum Q z z t)
      ?_ ?_ a c t u ha da ad dc dc' l
  · intro j jo a c t u _ _ aj _ jc left
    have uv := bo_prefix w am_refl (fun x y b d hx nx _ => obs.2.2 x y b d hx nx)
      left r ((rc_add_zero w jo).mp aj)
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr uv,
      (rc_add_zero w am_refl).mpr (am_rev ((am_zero w jc).mpr (.inl jo)))⟩
  intro i j hi ih ij x y k b hx jx xj jy jk left
  obtain ⟨m,xm⟩ := plus x e
  have hm := rc_succ hx xm
  have nm := roc_live w hx xm
  have im : Smaller Q e o i m := by
    obtain ⟨h,hh,jh⟩ := jx
    obtain ⟨p,hp⟩ := plus h e
    have jp := az_rotate w jh hp xm
    obtain ⟨q,eq⟩ := plus e p
    have he := rc_succ hh hp
    have qe := an_swap w eq
    exact ⟨q,rc_succ he qe,roc_live w he qe,az_rotate w ij eq jp⟩
  obtain ⟨_,hc,_,ic⟩ := id im
  have mi := defect_assoc w xm (an_swap w ij) xj
  obtain ⟨g,mg⟩ := obs.1 m hm nm
  have gj := grp.single (bk_single w data unit hm nm hi im mi mg) ij
  obtain ⟨p,bg⟩ := plus b g
  have mid := bo_next hx left xm (.inl ⟨cd_zero w hm am_refl,g,mg,bg⟩)
  have hj := rc_succ hi ij
  obtain ⟨s,_,is'⟩ := cd_mul w hi hj
  obtain ⟨z,hz,pz,zz⟩ := ih m j s p hm ⟨_,hc,ic⟩ mi ij is' mid
  obtain ⟨t,zt⟩ := plus z j
  have bj := (ag_rows w am_refl gj am_refl).mp bg
  refine ⟨t,count_add w hz hj zt,az_rotate w bj (an_swap w zt) pz,?_⟩
  obtain ⟨u,_,jj⟩ := cd_mul w hj hj
  have sj := ad_right w grp ij is' am_one_left jj
  have uj := ag_distrib w jy jj (am_one_right w (cd_axis w hj)) jk
  obtain ⟨p,jp⟩ := plus j j
  exact bp_grid w zz jp (az_rotate w sj jp uj) zt zt

theorem bk_split (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (unit : F e e)
    (hd : rc_count Q e o d) (ha : rc_count Q e o a)
    (da : Within Q e o d a) (ad : IntrinsicSum Q a d n)
    (dc : IntrinsicSum Q d e c) (dc' : am_mul Q e o d c t)
    (l : BOScan Q e o (BKAt Q e o F n) o a u)
    (total : BOTotal Q e o (BODiv Q e o F) n v) :
    ∃ z, rc_count Q e o z ∧ IntrinsicSum Q u z v ∧ IntrinsicSum Q z z t := by
  have hn := count_add w ha hd ad
  obtain ⟨b,all⟩ := bo_exists w (bk_at_data w data hn) (rc_null am_refl) hn
  obtain ⟨z,hz,uz,zz⟩ := bk_tail w data unit hn hd ha da ad dc dc' l all
  exact ⟨z,hz,(ag_rows w am_refl am_refl (am_rev (bk_transfer w data hn total all))).mp uz,zz⟩

#print axioms bk_tail
#print axioms bk_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
