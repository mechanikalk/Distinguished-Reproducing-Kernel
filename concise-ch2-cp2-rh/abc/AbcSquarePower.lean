import AbcFourth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c d j k m p q r t u v x y z : X}

/-- Raise c² ≤ 2r²q to the kth power. The bound on q^k supplies
    the extra r², and 2^k ≤ (2^k)² gives the square of the reading.
    A strict comparison in the other direction would survive squaring. -/
theorem abc_square_power (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (two : IntrinsicSum Q e e d) (cc : am_mul Q e o c c u)
    (rr : am_mul Q e o r r v) (vq : am_mul Q e o v q t)
    (dt : am_mul Q e o d t p) (up : Within Q e o u p)
    (dk : rpow_at Q e o d k j) (qk : rpow_at Q e o q k m)
    (qr : Within Q e o m v) (read : AbcReading Q e o c r k j x y z) :
    Within Q e o x z := by
  obtain ⟨ck,⟨l,kl,rl⟩,jy⟩ := read
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have hu := count_mul w hc hc cc
  have hv := count_mul w hr hr rr
  have ht := count_mul w hv hq vq
  have nt := aq_live w vq (aq_live w rr nr nr) nq
  have hj := abc_power_count w hd dk
  have hx := abc_power_count w hc ck
  have hy := abc_power_count w hr rl
  have hz := count_mul w hj hy jy
  have nz := aq_live w jy (abc_power_live w hd nd dk) (abc_power_live w hr nr rl)
  obtain ⟨a,rk,ha,_⟩ := abc_power w hr nr (rpow_count ck)
  have ra := (rpow_step w rk kl).mp rl
  obtain ⟨b,hb,aa⟩ := cd_mul w ha ha
  have vk := (rpow_product w rr rk rk).mpr aa
  obtain ⟨s,tk,hs,_⟩ := abc_power w ht nt (rpow_count qk)
  have bm := (rpow_product w vq vk qk).mp tk
  obtain ⟨i,_,js⟩ := cd_mul w hj hs
  obtain ⟨A,_,xx⟩ := cd_mul w hx hx
  have lower := abc_power_mono w hu (count_mul w hd ht dt) up
    ((rpow_product w cc ck ck).mpr xx) ((rpow_product w dt dk tk).mpr js)
  obtain ⟨n,hn,yy⟩ := cd_mul w hy hy
  have bv := aq_comm w (aq_quad w ra ra rr aa yy) (cd_axis w hb)
  have sn := abc_mul_mono w hb hv (abc_within_self w b) qr bm bv
  obtain ⟨g,_,jj⟩ := cd_mul w hj hj
  obtain ⟨C,_,zz⟩ := cd_mul w hz hz
  have upper := abc_mul_mono w hj hn (count_square_bound w hj jj) sn js
    (aq_quad w jy jy jj yy zz)
  refine (abc_order w hx hz).resolve_right ?_
  intro zx
  have strict := abc_power_strict w hz nz hx (abc_power_live w hc nc ck) zx nd
    (rpow_succ (rpow_one w (cd_axis w hz)) two zz)
    (rpow_succ (rpow_one w (cd_axis w hx)) two xx)
  exact read_no_back w strict (within_trans w lower upper)

#print axioms abc_square_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
