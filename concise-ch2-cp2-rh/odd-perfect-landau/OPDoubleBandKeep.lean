import OPDoubleBandHit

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

/-- Conversely every prime norm of an even input in the interval
    divides the same result, for every choice of product and projector. -/
theorem op_double_band_keep (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hn : rc_count Q e o n) (dn : Within Q e o d n) (dz : am_mul Q e o d n z)
    (test : OPDoubleBand Q e o d n y) (hx : rc_count Q e o x)
    (even : CountDvd Q e o d x) (ix : Smaller Q e o n x) (xz : Within Q e o x z)
    (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e s) (hs : CountPrime Q e o s) :
    CountDvd Q e o s y ∧ ¬ SameRow Q y e := by
  obtain ⟨a,m,u,v,h,nn,ae,prod,proj,hh,he,gcd⟩ := test
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  obtain ⟨i,hi,ni,ai⟩ := id ix
  have nx : ¬ SameRow Q x o := fun xo => ni (ro_proper w (roc_nonnegative w hn)
    (roc_nonnegative w hi) ((ag_rows w am_refl am_refl xo).mp ai)).2
  obtain ⟨j,hj,dj⟩ := even
  have nj : ¬ SameRow Q j o := fun jo => nx ((am_zero w dj).mpr (.inr jo))
  have jn := (op_bound w hj hn).resolve_right (fun ij =>
    read_no_back w (op_growth_three_scale w hd nd ij dz dj) xz)
  have band : OPResidueBand Q e o n j := ⟨hj,nj,jn⟩
  have ms := (op_double_band_order w hn nn ae hx nx xx ce).mpr ix
  have ox : IntrinsicSum Q o x x := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
  have xm := within_trans w xz (op_double_band_range w hn dn nn ae dz)
  have sy := (op_batch_unit w hd (rc_null am_refl) prod proj hh he gcd band dj ox nx xm xx ce).mpr
    ⟨ms,(count_image_prime w hs.1 hs.2.1).mp hs⟩
  refine ⟨sy,?_⟩
  intro ye
  obtain ⟨q,hq,sq⟩ := cd_move w sy am_refl ye
  exact hs.2.2.1 (factor_one w hs.1 hq sq).1

#print axioms op_double_band_keep
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
