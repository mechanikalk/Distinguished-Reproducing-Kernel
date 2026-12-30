import OPScanFresh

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

/-- An even root missed by the first scan lies beyond its last input. -/
theorem op_scan_root_after (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hh : rc_count Q e o h) (short : OPBatch Q e o d o h s)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o) (dy : CountDvd Q e o d y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n)
    (pn : CountDvd Q e o p n) (miss : ¬ CountDvd Q e o p s) :
    Smaller Q e o h y ∧ ∀ v, am_mul Q e o d h v → Smaller Q e o v y := by
  have hd := rc_succ (count_one w) two
  obtain ⟨j,hj,dj⟩ := dy
  have nj : ¬ SameRow Q j o := fun jo => ny ((am_zero w dj).mpr (.inr jo))
  have hjStrict : Smaller Q e o h j := by
    apply (op_bound w hj hh).resolve_left
    intro jh
    have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) y).1
    exact miss (cd_trans w pn (op_batch_include w hd (rc_null am_refl) short
      ⟨hj,nj,jh⟩ dj zero yy ce))
  have jy : Within Q e o j y := ⟨j,hj,(ri_double w two).mp dj⟩
  exact ⟨(op_bound w hy hh).resolve_left
    (fun yh => read_no_back w hjStrict (within_trans w jy yh)),
    fun _ dh => op_growth_three_scale w hd (roc_live w (count_one w) two) hjStrict dh dj⟩

/-- A prime beyond the long scan already has an even root on that scan.
    For a smaller prime take its even representative below the prime. -/
theorem op_scan_root (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (dg : am_mul Q e o d g a)
    (hh : rc_count Q e o h) (short : OPBatch Q e o d o h s)
    (hm : rc_count Q e o m) (long : OPBatch Q e o a o m u) (am : am_mul Q e o a m t)
    (hp : CountPrime Q e o p) (pu : CountDvd Q e o p u) (miss : ¬ CountDvd Q e o p s) :
    ∃ y c n, rc_count Q e o y ∧ (¬ SameRow Q y o) ∧ CountDvd Q e o d y ∧
      Smaller Q e o h y ∧ Smaller Q e o y p ∧ am_mul Q e o y y c ∧
      IntrinsicSum Q c e n ∧ CountDvd Q e o p n ∧ (Within Q e o p t ∨ CountDvd Q e o g y) := by
  have hd := rc_succ (count_one w) two
  have ha := count_mul w hd hg dg
  obtain ⟨k,l,x,b,r,band,ak,ol,xx,be,pr⟩ := op_batch_hit w ha (rc_null am_refl) long hp pu
  have ax := am_move w ak am_refl am_refl ((rc_add_zero w am_refl).mp (an_swap w ol))
  have hx := count_mul w ha band.1 ax
  have nx := aq_live w ax (aq_live w dg (roc_live w (count_one w) two) ng) band.2.1
  have divides : CountDvd Q e o a x := ⟨k,band.1,ax⟩
  have dx : CountDvd Q e o d x := cd_trans w ⟨g,hg,dg⟩ divides
  rcases op_bound w hp.1 (count_mul w ha hm am) with pt|tp
  · have odd : ¬ CountDvd Q e o d p := by
      intro dp
      obtain ⟨i,hi,di⟩ := cd_diff w hd (count_one w) (cd_trans w dx ⟨x,hx,xx⟩)
        (cd_trans w dp pr) be
      have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      exact am_one_live w (rc_injective w two zero (factor_one w hd hi di).1)
    obtain ⟨y,c,n,hy,ny,dy,yp,yy,ce,pn⟩ := op_even_root w two hp odd ⟨x,b,r,hx,xx,be,pr⟩
    exact ⟨y,c,n,hy,ny,dy,(op_scan_root_after w two hh short hy ny dy yy ce pn miss).1,
      yp,yy,ce,pn,.inl pt⟩
  have xt := op_within_mul w ha band.2.2 ax am
  have xp := (op_bound w hp.1 hx).resolve_left (fun px => read_no_back w tp (within_trans w px xt))
  have gx : CountDvd Q e o g x := cd_trans w ⟨d,hd,aq_comm w dg (cd_axis w hg)⟩ divides
  exact ⟨x,b,r,hx,nx,dx,(op_scan_root_after w two hh short hx nx dx xx be pr miss).1,
    xp,xx,be,pr,.inr gx⟩

#print axioms op_scan_root_after
#print axioms op_scan_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
