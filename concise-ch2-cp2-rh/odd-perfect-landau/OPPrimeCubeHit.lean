import OPCubeObstruction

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

/-- Build a repeated prime and a different prime above a given bound.
    At h divisible by all the small counts, both N(2h) and N(h)
    avoid the small primes. The lift supplies the joint product hit. -/
theorem op_prime_cube_hit (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m) :
    ∃ z c s p q r v, rc_count Q e o z ∧ Smaller Q e o m z ∧ CountDvd Q e o d z ∧
      am_mul Q e o z z c ∧ IntrinsicSum Q c e s ∧
      CountPrime Q e o p ∧ CountPrime Q e o q ∧ (¬ SameRow Q p q) ∧
      Smaller Q e o m p ∧ Smaller Q e o m q ∧
      am_mul Q e o p p r ∧ am_mul Q e o r q v ∧ CountDvd Q e o v s ∧
      ∀ u, CountPrime Q e o u → CountDvd Q e o u s → Smaller Q e o m u := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  obtain ⟨j,me⟩ := plus m e
  have hj := rc_succ hm me
  obtain ⟨k,hk,nk,all⟩ := count_common_multiple w hj
  obtain ⟨h,hh,dk⟩ := cd_mul w hd hk
  have nh := aq_live w dk nd nk
  obtain ⟨x,dbl⟩ := plus h h
  have hx := count_add w hh hh dbl
  have nx := aq_live w ((ri_double w two).mpr dbl) nd nh
  obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
  obtain ⟨b,ae⟩ := plus a e
  obtain ⟨i,hi,h2⟩ := cd_mul w hh hh
  obtain ⟨t,ie⟩ := plus i e
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  obtain ⟨p,hp,pb⟩ := count_prime_factor w (rc_succ ha ae) (roc_live w ha ae)
    (fun be => aq_live w xx nx nx (rc_injective w ae zero be))
  obtain ⟨q,hq,qt⟩ := count_prime_factor w (rc_succ hi ie) (roc_live w hi ie)
    (fun te => aq_live w h2 nh nh (rc_injective w ie zero te))
  obtain ⟨g,bd⟩ := plus b d
  obtain ⟨z,hz,gh⟩ := cd_mul w (count_add w (rc_succ ha ae) hd bd) hh
  obtain ⟨c,_,zz⟩ := cd_mul w hz hz
  obtain ⟨s,ce⟩ := plus c e
  obtain ⟨l,_,bb⟩ := cd_mul w (rc_succ ha ae) (rc_succ ha ae)
  obtain ⟨lt,cop,_⟩ := op_lift_complete w two hh dbl xx ae bd bb gh zz ce h2 ie
  have ne : ¬ SameRow Q p q := fun pq => hq.2.2.1 (cop q hq.1 (cd_move w pb pq am_refl) qt)
  obtain ⟨r,hr,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨v,_,rq⟩ := cd_mul w hr hq.1
  have rl := op_pair_dvd w hp.1 (rc_succ ha ae) pb pb pp bb
  have vs := op_pair_dvd w hq.1 (rc_succ hi ie) rl qt rq lt
  have gg := count_add w (rc_succ ha ae) hd bd
  have hz' : CountDvd Q e o h z := ⟨g,gg,aq_comm w gh (cd_axis w hh)⟩
  have kz := cd_trans w (show CountDvd Q e o k h from ⟨d,hd,aq_comm w dk (cd_axis w hk)⟩) hz'
  have nz : ¬ SameRow Q z o := by
    intro zo
    have go' := ((am_zero w gh).mp zo).resolve_right nh
    exact nd (ro_proper w (roc_nonnegative w (rc_succ ha ae)) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl go').mp bd)).2
  have jz := divisor_within w hj nz (cd_trans w (all j hj (roc_live w hm me)
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩) kz)
  have mz := (op_bound w hz hm).resolve_left (fun zm =>
    read_no_back w ⟨e,count_one w,am_one_live w,me⟩ (within_trans w jz zm))
  have far : ∀ u, CountPrime Q e o u → CountDvd Q e o u s → Smaller Q e o m u := by
    intro u hu us
    refine (op_bound w hu.1 hm).resolve_left ?_
    intro um
    have uz := cd_trans w (all u hu.1 hu.2.1 (within_trans w um ⟨e,count_one w,me⟩)) kz
    obtain ⟨y,hy,uy⟩ := cd_diff w hu.1 (count_one w) (cd_trans w uz ⟨z,hz,zz⟩) us ce
    exact hu.2.2.1 (factor_one w hu.1 hy uy).1
  have ps := cd_trans w (show CountDvd Q e o p r from ⟨p,hp.1,pp⟩)
    (cd_trans w (show CountDvd Q e o r v from ⟨q,hq.1,rq⟩) vs)
  have qs := cd_trans w (show CountDvd Q e o q v from ⟨r,hr,aq_comm w rq (cd_axis w hq.1)⟩) vs
  exact ⟨z,c,s,p,q,r,v,hz,mz,cd_trans w ⟨k,hk,dk⟩ hz',zz,ce,hp,hq,ne,
    far p hp ps,far q hq qs,pp,rq,vs,far⟩

#print axioms op_prime_cube_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
