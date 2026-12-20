import OPSquareRootLift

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

/-- Reflect the reduced root at an odd modulus. The two positive
    inputs sum to q and cannot coincide, so the smaller has double
    strictly below q. -/
theorem op_lower_exists (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o) (ne : ¬ SameRow Q q e)
    (oq : ¬ CountDvd Q e o d q) (root : TurnRoot Q e o q) :
    ∃ y c s j, rc_count Q e o y ∧ (¬ SameRow Q y o) ∧ am_mul Q e o y y c ∧
      IntrinsicSum Q c e s ∧ CountDvd Q e o q s ∧ IntrinsicSum Q y y j ∧
      Smaller Q e o j q := by
  obtain ⟨x,a,b,hx,nx,⟨y,hy,ny,xy⟩,xx,ae,qb⟩ := op_reduce_root w hq nq ne root
  have plus := (an_group w).reversible.toProbeSum.total
  rcases op_bound w hx hy with ⟨k,hk,xk⟩|⟨k,hk,nk,yk⟩
  · obtain ⟨j,dx⟩ := plus x x
    have jk := bezout_translate w xk dx xy
    have nk : ¬ SameRow Q k o := fun ko => oq (cd_move w
      (show CountDvd Q e o d j from ⟨x,hx,(ri_double w two).mpr dx⟩)
      am_refl ((rc_add_zero w ko).mp jk))
    exact ⟨x,a,b,j,hx,nx,xx,ae,qb,dx,k,hk,nk,jk⟩
  obtain ⟨j,dy⟩ := plus y y
  obtain ⟨c,_,yy⟩ := cd_mul w hy hy
  obtain ⟨s,ce⟩ := plus c e
  exact ⟨y,c,s,j,hy,ny,yy,ce,op_mirror w hq hx hy xy xx ae yy ce qb,dy,
    k,hk,nk,bezout_translate w yk dy (an_swap w xy)⟩

/-- For x ≤ y, the square of p divides (x+y)(y−x). If p divided
    both factors it would divide 2y and then y, contradicting the
    root test. The whole square must divide one of the factors. -/
theorem op_lower_ordered (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (pd : CountPrime Q e o d) (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pp : am_mul Q e o p p q)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a)
    (ae : IntrinsicSum Q a e b) (qb : CountDvd Q e o q b)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y c)
    (ce : IntrinsicSum Q c e s) (qs : CountDvd Q e o q s)
    (dy : IntrinsicSum Q y y j) (jq : Smaller Q e o j q)
    (hk : rc_count Q e o k) (xk : IntrinsicSum Q x k y) : SameRow Q x y := by
  rcases hs_row_cases w k o with ko|nk
  · exact (rc_add_zero w ko).mp xk
  have hq := count_mul w hp.1 hp.1 pp
  have pow := rpow_succ (rpow_one w (cd_axis w hp.1)) two pp
  have law := an_group w
  obtain ⟨t,xy⟩ := law.reversible.toProbeSum.total x y
  have ht := count_add w hx hy xy
  have tk := bezout_translate w xk (an_swap w xy) dy
  obtain ⟨u,_,xu⟩ := cd_mul w hx hy
  obtain ⟨v,_,xv⟩ := cd_mul w hx hk
  obtain ⟨i,_,yi⟩ := cd_mul w hy hk
  obtain ⟨l,hl,tl⟩ := cd_mul w ht hk
  have av := ag_distrib w xk xx xv xu
  have ui := ag_distrib w xk (aq_comm w xu (cd_axis w hy)) yi yy
  have vi := ad_right w law xy xv yi tl
  have bl := bezout_translate w (az_rotate w av vi ui) (an_swap w ae) (an_swap w ce)
  have ql := cd_diff w hq hl qb qs bl
  rcases cd_decide w hp.1 hk with pk|miss
  · have nt : ¬ CountDvd Q e o p t := by
      intro pt
      have py := op_peel w pd hy ((ri_double w two).mpr dy) hp.1 odd (cd_add w pt pk tk)
      have pc := cd_trans w py ⟨y,hy,yy⟩
      have ps := cd_trans w (show CountDvd Q e o p q from ⟨p,hp.1,pp⟩) qs
      obtain ⟨m,hm,pm⟩ := cd_diff w hp.1 (count_one w) pc ps ce
      exact hp.2.2.1 (factor_one w hp.1 hm pm).1
    have qk := op_power_cancel w hp pow ht hk nt tl ql
    exact (read_no_back w jq (within_trans w (divisor_within w hq nk qk)
      ⟨t,ht,an_swap w tk⟩)).elim
  have ny : ¬ SameRow Q y o := fun yo => nk (ro_proper w (roc_nonnegative w hx)
    (roc_nonnegative w hk) ((ag_rows w am_refl am_refl yo).mp xk)).2
  have nt : ¬ SameRow Q t o := fun to' => ny (ro_proper w (roc_nonnegative w hx)
    (roc_nonnegative w hy) ((ag_rows w am_refl am_refl to').mp xy)).2
  have qt := op_power_cancel w hp pow hk ht miss (aq_comm w tl (cd_axis w hk)) ql
  exact (read_no_back w jq (within_trans w (divisor_within w hq nt qt) ⟨k,hk,tk⟩)).elim

/-- The turn at an odd prime selects a unique positive root whose
    double lies strictly below the square of that prime. -/
theorem op_lower_root (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (root : TurnRoot Q e o p) (pp : am_mul Q e o p p q) :
    ∃ y c s j, rc_count Q e o y ∧ (¬ SameRow Q y o) ∧ am_mul Q e o y y c ∧
      IntrinsicSum Q c e s ∧ CountDvd Q e o q s ∧ IntrinsicSum Q y y j ∧
      Smaller Q e o j q ∧
      ∀ z a b k, rc_count Q e o z → am_mul Q e o z z a → IntrinsicSum Q a e b →
        CountDvd Q e o q b → IntrinsicSum Q z z k → Smaller Q e o k q → SameRow Q z y := by
  have hd := rc_succ (count_one w) two
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hi hj => factor_two w hi hj two⟩
  have hq := count_mul w hp.1 hp.1 pp
  have nq := aq_live w pp hp.2.1 hp.2.1
  have ne : ¬ SameRow Q q e := fun qe =>
    hp.2.2.1 (factor_one w hp.1 hp.1 (am_move w pp am_refl am_refl qe)).1
  have oq : ¬ CountDvd Q e o d q := fun dq =>
    odd ((count_euclid w pd hp.1 hp.1 pp dq).resolve_left odd)
  obtain ⟨y,c,s,j,hy,ny,yy,ce,qs,dy,jq⟩ := op_lower_exists w two hq nq ne oq
    (op_square_root_lift w two hp odd root pp)
  refine ⟨y,c,s,j,hy,ny,yy,ce,qs,dy,jq,?_⟩
  intro z a b k hz zz ae qb dz kq
  rcases rc_distance w hz hy with ⟨l,hl,zl|yl⟩
  · exact op_lower_ordered w two pd hp odd pp hz zz ae qb hy yy ce qs dy jq hl zl
  exact am_rev (op_lower_ordered w two pd hp odd pp hy yy ce qs hz zz ae qb dz kq hl yl)

#print axioms op_lower_exists
#print axioms op_lower_ordered
#print axioms op_lower_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
