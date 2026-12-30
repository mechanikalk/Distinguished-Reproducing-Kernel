import OPSmallReturn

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

/-- The two divisors can be multiplied even when they share primes,
    provided the two readings are also multiplied with multiplicity. -/
theorem op_pair_dvd (w : rw_marked Q e o f M D P)
    (hy : rc_count Q e o y) (hb : rc_count Q e o b)
    (xa : CountDvd Q e o x a) (yb : CountDvd Q e o y b)
    (xy : am_mul Q e o x y m) (ab : am_mul Q e o a b c) :
    CountDvd Q e o m c := by
  obtain ⟨u,hu,xu⟩ := xa
  obtain ⟨v,hv,yv⟩ := yb
  obtain ⟨n,_,ub⟩ := cd_mul w hu hb
  obtain ⟨j,_,uy⟩ := cd_mul w hu hy
  obtain ⟨k,hk,uv⟩ := cd_mul w hu hv
  have jv := am_compose w uy yv ub
  have yk := op_reassociate w (aq_comm w uy (cd_axis w hy)) uv jv
  exact ⟨k,hk,am_compose w xy yk (op_reassociate w xu ub ab)⟩

/-- All prime factors have appeared earlier precisely when three
    earlier readings suffice to supply the entire norm. Reuse of an
    earlier input is allowed. No choice of a factorization is an input. -/
theorem op_three_returns (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) :
    (∀ p, CountPrime Q e o p → CountDvd Q e o p b → Within Q e o p x) ↔
      ∃ y c s z g r j h v u m, rc_count Q e o y ∧ CountDvd Q e o d y ∧
        Smaller Q e o y x ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧
        rc_count Q e o z ∧ CountDvd Q e o d z ∧ Smaller Q e o z x ∧
        am_mul Q e o z z g ∧ IntrinsicSum Q g e r ∧
        rc_count Q e o j ∧ CountDvd Q e o d j ∧ Smaller Q e o j x ∧
        am_mul Q e o j j h ∧ IntrinsicSum Q h e v ∧
        am_mul Q e o s r u ∧ am_mul Q e o u v m ∧ CountDvd Q e o b m := by
  constructor
  · intro all
    obtain ⟨i,p,k,l,hi,hp,hk,ip,lk,ix,px,kx⟩ := op_three_pieces w hx nx xx ae all
    have hl := count_mul w hi hp.1 ip
    have lb : CountDvd Q e o l b := ⟨k,hk,lk⟩
    obtain ⟨y,c,s,hy,dy,yx,_,yy,ce,is'⟩ := op_smaller_return w two hx nx dx xx ae hi
      (cd_trans w ⟨p,hp.1,ip⟩ lb) ix
    obtain ⟨z,g,r,hz,dz,zx,_,zz,ge,pr⟩ := op_smaller_return w two hx nx dx xx ae hp.1
      (cd_trans w ⟨i,hi,aq_comm w ip (cd_axis w hp.1)⟩ lb) px
    obtain ⟨j,h,v,hj,dj,jx,_,jj,he,kv⟩ := op_smaller_return w two hx nx dx xx ae hk
      ⟨l,hl,aq_comm w lk (cd_axis w hk)⟩ kx
    have hr := rc_succ (count_mul w hz hz zz) ge
    have hv := rc_succ (count_mul w hj hj jj) he
    obtain ⟨u,hu,sr⟩ := cd_mul w (rc_succ (count_mul w hy hy yy) ce) hr
    obtain ⟨m,_,uv⟩ := cd_mul w hu hv
    have lu := op_pair_dvd w hp.1 hr is' pr ip sr
    exact ⟨y,c,s,z,g,r,j,h,v,u,m,hy,dy,yx,yy,ce,hz,dz,zx,zz,ge,hj,dj,jx,jj,he,sr,uv,
      op_pair_dvd w hk hv lu kv lk uv⟩
  rintro ⟨y,c,s,z,g,r,j,h,v,u,m,hy,dy,yx,yy,ce,hz,dz,zx,zz,ge,hj,dj,jx,jj,he,sr,uv,bm⟩ p hp pb
  apply (op_earlier w two hx dx xx ae hp pb).mpr
  have hs := rc_succ (count_mul w hy hy yy) ce
  have hr := rc_succ (count_mul w hz hz zz) ge
  have hv := rc_succ (count_mul w hj hj jj) he
  rcases count_euclid w hp (count_mul w hs hr sr) hv uv (cd_trans w pb bm) with pu|pv
  · rcases count_euclid w hp hs hr sr pu with ps|pr
    · exact ⟨y,c,s,hy,dy,yx,yy,ce,ps⟩
    exact ⟨z,g,r,hz,dz,zx,zz,ge,pr⟩
  exact ⟨j,h,v,hj,dj,jx,jj,he,pv⟩

#print axioms op_pair_dvd
#print axioms op_three_returns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
