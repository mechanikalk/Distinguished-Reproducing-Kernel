import BWMod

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
variable {g h A B E F G H J N R S T U V W Y Z : X}

theorem bw_local (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (jn : am_mul Q e o j n k)
    (hd : rc_count Q e o d) (cube : hs_cube Q e o d c)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o)
    (hp : CountPrime Q e o p) (pn : ¬ SameRow Q p n)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xr : IntrinsicSum Q x d R) (jr : am_mul Q e o j R T) (ky : am_mul Q e o k y U) :
    BWMod Q e o p E F T U ↔ BQPoint Q e o p c x y := by
  have hn := rc_succ (count_one w) two
  have hk := count_mul w (count_mul w hn hn nn) hn jn
  obtain ⟨l,hl,kk⟩ := cd_mul w hk hk
  have miss := bw_odd w hp two pn nn jn kk
  exact bw_transfer w two en nn jn hd cube qd Ad aa he jf hp.1 hp.2.1 kk hp.1 hp.2.1
    (fun _ _ _ _ => bw_cancel w hp hl miss) hx hy xr jr ky

/-- With the modulus scaled too, every nonzero modulus works.
    This includes the even rows skipped in the one-prime rule. -/
theorem bw_scaled (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (jn : am_mul Q e o j n k)
    (hd : rc_count Q e o d) (cube : hs_cube Q e o d c)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (kk : am_mul Q e o k k l) (lp : am_mul Q e o l p a)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xr : IntrinsicSum Q x d R) (jr : am_mul Q e o j R T) (ky : am_mul Q e o k y U) :
    BWMod Q e o a E F T U ↔ BQPoint Q e o p c x y := by
  have hn := rc_succ (count_one w) two
  have hk := count_mul w (count_mul w hn hn nn) hn jn
  have hl := count_mul w hk hk kk
  have live := ri_two_live w two
  have nk := aq_live w jn (aq_live w nn live live) live
  have nl := aq_live w kk nk nk
  exact bw_transfer w two en nn jn hd cube qd Ad aa he jf hp np kk (count_mul w hl hp lp) (aq_live w lp nl np)
    (fun _ _ _ _ => bw_scale w hp np hl nl lp) hx hy xr jr ky

/-- Without the corresponding change of modulus, every cell
    passes the discriminant test at two. -/
theorem bw_blank (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (jn : am_mul Q e o j n k)
    (hd : rc_count Q e o d) (cube : hs_cube Q e o d c)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xr : IntrinsicSum Q x d R) (jr : am_mul Q e o j R T) (ky : am_mul Q e o k y U) :
    BWMod Q e o n E F T U := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨_,dd,dc⟩ := id cube
  have hc := count_mul w hd (count_mul w hd hd dd) dc
  have hn := rc_succ (count_one w) two
  have hj := count_mul w hn hn nn
  have hk := count_mul w hj hn jn
  obtain ⟨i,hi,xx⟩ := cd_mul w hx hx
  obtain ⟨Z,hZ,xi⟩ := cd_mul w hx hi
  obtain ⟨B,zc⟩ := grp.reversible.toProbeSum.total Z c
  obtain ⟨v,hv,yy⟩ := cd_mul w hy hy
  obtain ⟨l,hl,kk⟩ := cd_mul w hk hk
  obtain ⟨G,_,lb⟩ := cd_mul w hl (count_add w hZ hc zc)
  obtain ⟨W,_,lv⟩ := cd_mul w hl hv
  have xc : hs_cube Q e o x Z := ⟨i,xx,xi⟩
  obtain ⟨S,N,te,delta,tn⟩ := bw_measure w two en nn jn cube qd Ad aa he jf xr jr xc zc kk lb
  have nl : CountDvd Q e o n l := cd_trans w ⟨j,hj,aq_comm w jn (cd_axis w hn)⟩ ⟨k,hk,kk⟩
  have same : ∀ a b, rc_count Q e o a → am_mul Q e o l a b → CongruentCount Q e o n o b := by
    intro a b ha la
    obtain ⟨z,hz,nz⟩ := cd_trans w nl ⟨a,ha,la⟩
    exact residue_add_multiple w (rc_null am_refl) hn (ri_two_live w two) hz nz (zero b).1
  exact ⟨S,N,G,W,te,delta,tn,aq_quad w kk yy ky ky lv,
    residue_trans w hn (residue_symm (same _ _ (count_add w hZ hc zc) lb)) (same _ _ hv lv)⟩

#print axioms bw_local
#print axioms bw_scaled
#print axioms bw_blank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
