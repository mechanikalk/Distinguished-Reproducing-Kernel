import BBReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d n t x y : X}

/-- The first scan at the new endpoint adds its quotient to the second scan. -/
theorem bsp_quotient (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ha : rc_count Q e o a) (ab : IntrinsicSum Q a e b)
    (old : BKAt Q e o (BAOnes Q e) a d x)
    (new : BKAt Q e o (BAOnes Q e) b d y) :
    ∃ q r, CountDivision Q e o d b q r ∧ IntrinsicSum Q x q y := by
  obtain ⟨_,q,r,_,_,_,_,_,_,_,_,_,div,_,_,_,_,_,first,stride,_⟩ :=
    bk_interpolate w (ba_ones w) hd nd (rc_succ ha ab) new
  have data := bo_sum_data w (bk_stride w (ba_ones w) hd nd)
  exact ⟨q,r,div,(ag_rows w am_refl (ba_triangle_scan w first) am_refl).mp
    (bk_next w data ha ab old stride new)⟩

/-- Moving the endpoint by one full spacing increases each first scan
    by one. The hit at the spacing itself supplies the initial unit. -/
theorem bsp_shift (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ha : rc_count Q e o a) (ad : IntrinsicSum Q a d n)
    (ae : IntrinsicSum Q a e t)
    (old : BKAt Q e o (BAOnes Q e) a d x)
    (new : BKAt Q e o (BAOnes Q e) n d y) : IntrinsicSum Q x t y := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have data := bo_sum_data w (bk_stride w (ba_ones w) hd nd)
  refine rc_induct ha (fun a => ∀ n t x y, IntrinsicSum Q a d n → IntrinsicSum Q a e t →
    BKAt Q e o (BAOnes Q e) a d x → BKAt Q e o (BAOnes Q e) n d y →
    IntrinsicSum Q x t y) ?_ ?_ n t x y ad ae old new
  · intro a ao n t x y ad ae old new
    have small : Smaller Q e o a d :=
      ⟨d,hd,nd,an_swap w ((rc_add_zero w ao).mpr am_refl)⟩
    have ay := bk_single w (ba_ones w) am_refl hd nd (rc_null ao) small (an_swap w ad) new
    exact an_swap w ((rc_add_zero w (bk_empty w ao old)).mpr (grp.single ae ay))
  intro i j hi ih ij n t x y jd je old new
  obtain ⟨m,im⟩ := plus i d
  have hm := count_add w hi hd im
  have mn := bp_swap w ij jd im
  obtain ⟨u,atI⟩ := bo_exists w data (rc_null am_refl) hi
  obtain ⟨v,atM⟩ := bo_exists w data (rc_null am_refl) hm
  obtain ⟨q,r,⟨hq,hr,rd,p,dq,pr⟩,uq⟩ := bsp_quotient w hd nd hi ij atI old
  obtain ⟨s,_,div,vs⟩ := bsp_quotient w hd nd hm mn atM new
  obtain ⟨l,ql⟩ := plus q e
  have hl := rc_succ hq ql
  obtain ⟨z,_,dl⟩ := cd_mul w hd hl
  have pd := ag_distrib w ql dq (am_one_right w (cd_axis w hd)) dl
  have shifted : CountDivision Q e o d n l r :=
    ⟨hl,hr,rd,z,dl,bp_swap w pr jd pd⟩
  have qs := (ag_rows w am_refl am_refl (residue_unique w hd shifted div).1).mp ql
  exact bp_grid w (ih m j u v im ij atI atM) qs vs uq je

#print axioms bsp_quotient
#print axioms bsp_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
