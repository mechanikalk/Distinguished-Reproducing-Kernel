import BMcAt
import BMcStage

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
variable {G H : X → X → Prop}

/-- Cancel the common positive count m, then compare the nonnegative
    roots. The comparison also holds when either scan vanishes. -/
theorem bmc_root (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (ha : rc_count Q e o a) (aa : am_mul Q e o a a b) (bm : am_mul Q e o b m c)
    (ct : Within Q e o c t) (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (cmp : BMcCmp Q e o t m u v) (au : am_mul Q e o a u d) : Within Q e o d v := by
  have hd := count_mul w ha hu au
  obtain ⟨i,hi,uu⟩ := cd_mul w hu hu
  obtain ⟨j,hj,vv⟩ := cd_mul w hv hv
  obtain ⟨k,hk,dd⟩ := cd_mul w hd hd
  obtain ⟨x,_,ti⟩ := cd_mul w ht hi
  obtain ⟨y,_,mj⟩ := cd_mul w hm hj
  obtain ⟨z,_,mk⟩ := cd_mul w hm hk
  have bi := aq_quad w au au aa uu dd
  have ci := am_compose w (aq_comm w bm (cd_axis w hm)) bi mk
  have zx := be_mono w hi ct (aq_comm w ci (cd_axis w hi)) (aq_comm w ti (cd_axis w hi))
  have kj := be_order w hm nm hk hj mk mj (within_trans w zx (cmp i j x y uu vv ti mj))
  rcases hs_row_cases w d o with zero|live
  · exact ⟨v,hv,an_swap w ((rc_add_zero w zero).mpr am_refl)⟩
  obtain ⟨r,hr,dr|vr⟩ := rc_distance w hd hv
  · exact ⟨r,hr,dr⟩
  obtain ⟨_,_,dv⟩ := cd_mul w hd hv
  exact be_order w hd live hd hv dd dv (within_trans w kj
    (be_mono w hv ⟨r,hr,vr⟩ vv (aq_comm w dv (cd_axis w hv))))

/-- Use clearing u l at both rough endpoints, with u = s + 1.
    The original unit scan fits through u x, and doubling the rough
    magnitude scan fits under the original scan cleared by 2u l. -/
theorem bmc_cover (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (out : BOData Q e o H)
    (retain : ∀ n x, BSpAvoid Q e o s n → G n x → H n x)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (ha : rc_count Q e o a) (aa : am_mul Q e o a a b) (bm : am_mul Q e o b m c)
    (ct : Within Q e o c t) (at' : BMcAt Q e o G s t m)
    (su : IntrinsicSum Q s e u) (uu : IntrinsicSum Q u u v) (tu : am_mul Q e o t u y) :
    BMcCover Q e o y v a (BSmSize Q e o H) := by
  intro x i n l r U V hx nx yx ii hl cover vl src dst z az
  have hu := rc_succ hs su
  have nu := roc_live w hs su
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hp := rc_succ (count_one w) two
  obtain ⟨d,hd,ux⟩ := cd_mul w hu hx
  have td := bhc_assoc w tu ux yx
  obtain ⟨hn,_,dn⟩ := bmag_bounds w ht nt hd (aq_live w ux nu nx) td ii
  have xd := divisor_within w hx (aq_live w ux nu nx) ⟨u,hu,aq_comm w ux (cd_axis w hx)⟩
  obtain ⟨j,hj,ul⟩ := cd_mul w hu hl
  have pj := bhc_assoc w ((ri_double w two).mpr uu) ul vl
  obtain ⟨early,all⟩ := bmag_clears w hu ul cover dn
  obtain ⟨U',up⟩ := bo_exists w
    (bnp_part w (bsp_rough_data w (ba_ones w) hs ns) hj) (rc_null am_refl) hd
  obtain ⟨V',vp⟩ := bo_exists w
    (bnp_part w (bsp_rough_data w (bmag_size_data w data) hs ns) hj) (rc_null am_refl) hn
  have low := bmd_lower w hs ns su hl early ul ux (bo_inside w) xd src up
  obtain ⟨W,pv,high⟩ := bmd_upper w data out retain hs ns hj all two pj vp dst
  have cmp := at' d i n j U' V' W hd td ii hj all up vp ((ri_double w two).mp pv)
  have hU := (biv_seen w up (fun _ _ _ _ _ => bnp_count w)).1
  have hV := (biv_seen w vp (fun _ _ _ _ _ => bnp_count w)).1
  obtain ⟨_,_,au⟩ := cd_mul w ha hU
  have mid := bmc_root w ht hm nm ha aa bm ct hU (count_mul w hp hV pv) cmp au
  exact within_trans w (be_mono w ha low az au) (within_trans w mid high)

#print axioms bmc_root
#print axioms bmc_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
