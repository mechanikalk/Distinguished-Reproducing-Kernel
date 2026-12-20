import OPCoprimeProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- At distinct even inputs sharing an odd prime, either the sum or
    the positive gap is a multiple of that prime. Both are even, so
    the sum reaches at least twice the prime in either case. -/
theorem op_root_sum_bound (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) (pb : CountDvd Q e o p b)
    (hz : rc_count Q e o z) (dz : CountDvd Q e o d z) (xz : Smaller Q e o x z)
    (zz : am_mul Q e o z z g) (ge : IntrinsicSum Q g e r) (pr : CountDvd Q e o p r)
    (pp : IntrinsicSum Q p p l) (xt : IntrinsicSum Q x z t) : Within Q e o l t := by
  obtain ⟨k,hk,nk,xk⟩ := xz
  have ht := count_add w hx hz xt
  obtain ⟨u,_,xu⟩ := cd_mul w hx hz
  obtain ⟨v,_,xv⟩ := cd_mul w hx hk
  obtain ⟨j,_,zj⟩ := cd_mul w hz hk
  obtain ⟨m,hm,tm⟩ := cd_mul w ht hk
  have av := ag_distrib w xk xx xv xu
  have uj := ag_distrib w xk (aq_comm w xu (cd_axis w hz)) zj zz
  have vj := ad_right w (an_group w) xt xv zj tm
  have bm := bezout_translate w (az_rotate w av vj uj) (an_swap w ae) (an_swap w ge)
  rcases count_euclid w hp ht hk tm (cd_diff w hp.1 hm pb pr bm) with pt|pk
  · have nz : ¬ SameRow Q z o := fun zo => nk (ro_proper w (roc_nonnegative w hx)
      (roc_nonnegative w hk) ((ag_rows w am_refl am_refl zo).mp xk)).2
    have nt : ¬ SameRow Q t o := fun to' => nz (ro_proper w (roc_nonnegative w hx)
      (roc_nonnegative w hz) ((ag_rows w am_refl am_refl to').mp xt)).2
    exact op_twice w hp.1 nt pt (fun tp => odd (cd_move w (cd_add w dx dz xt) am_refl tp)) pp
  have dk := cd_diff w (rc_succ (count_one w) two) hk dx dz xk
  have lk := op_twice w hp.1 nk pk (fun kp => odd (cd_move w dk am_refl kp)) pp
  have kz : Within Q e o k z := ⟨x,hx,an_swap w xk⟩
  exact within_trans w (within_trans w lk kz) ⟨x,hx,an_swap w xt⟩

/-- Reflect the first even input in the prime. The reflected point
    attains the lower bound on the sum and is the next even hit. -/
theorem op_next (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x) (xp : Smaller Q e o x p)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) (pb : CountDvd Q e o p b) :
    ∃ y c s l, rc_count Q e o y ∧ (¬ SameRow Q y o) ∧ CountDvd Q e o d y ∧
      Smaller Q e o x y ∧ IntrinsicSum Q p p l ∧ IntrinsicSum Q y x l ∧
      am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o p s ∧
      ∀ z g r, rc_count Q e o z → CountDvd Q e o d z → Smaller Q e o x z →
        am_mul Q e o z z g → IntrinsicSum Q g e r → CountDvd Q e o p r → Within Q e o y z := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨k,hk,nk,xk⟩ := xp
  obtain ⟨y,pk⟩ := plus p k
  have hy := count_add w hp.1 hk pk
  have ny : ¬ SameRow Q y o := fun yo => nk (ro_proper w (roc_nonnegative w hp.1)
    (roc_nonnegative w hk) ((ag_rows w am_refl am_refl yo).mp pk)).2
  obtain ⟨j,hj,dk⟩ := cd_mul w (rc_succ (count_one w) two) hk
  have xj := az_rotate w xk (ad_right w (an_group w) two am_one_left am_one_left dk) pk
  have lt : Smaller Q e o x y :=
    ⟨j,hj,aq_live w dk (roc_live w (count_one w) two) nk,xj⟩
  obtain ⟨l,pp⟩ := plus p p
  have xy := az_rotate w xk (an_swap w pk) pp
  obtain ⟨u,_,kk⟩ := cd_mul w hk hk
  obtain ⟨v,ue⟩ := plus u e
  have pv := op_mirror w hp.1 hx hk xk xx ae kk ue pb
  obtain ⟨c,_,yy⟩ := cd_mul w hy hy
  obtain ⟨s,ce⟩ := plus c e
  have ky := residue_add_multiple w hk hp.1 hp.2.1 (count_one w)
    (am_one_right w (cd_axis w hp.1)) (an_swap w pk)
  have vs := residue_add_right w hp.1 hp.2.1 (residue_mul w hp.1 hp.2.1 ky ky kk yy)
    (count_one w) ue ce
  refine ⟨y,c,s,l,hy,ny,cd_add w dx ⟨k,hk,dk⟩ xj,lt,pp,an_swap w xy,yy,ce,
    residue_dvd_transport w hp.1 vs pv,?_⟩
  intro z g r hz dz xz zz ge pr
  obtain ⟨t,xt⟩ := plus x z
  exact (op_shift w xy xt).mp
    (op_root_sum_bound w two hp odd hx dx xx ae pb hz dz xz zz ge pr pp xt)

#print axioms op_root_sum_bound
#print axioms op_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
