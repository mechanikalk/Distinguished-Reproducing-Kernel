import OPOrbitLimit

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


/-- A prime-power reading at positive exponent returns to one
    at its own base and is not itself the unit. -/
theorem op_orbit_read (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j a)
    (power : DivisorRead Q e o a i b) (nj : ¬ SameRow Q j o) :
    CongruentCount Q e o q b e ∧ ¬ SameRow Q b e := by
  have one := count_one w
  have nq : ¬ CountDvd Q e o q e := by
    rintro ⟨y,hy,qy⟩
    exact hq.2.2.1 (factor_one w hq.1 hy qy).1
  obtain ⟨l,hl,le⟩ := (rc_cases (rpow_count full)).resolve_left nj
  obtain ⟨y,_,ql,_⟩ := rpow_total w (cd_axis w hq.1) hl
  have hy := op_period_power_count w hq.1 ql
  obtain ⟨u,v,prev,_,hv,_⟩ := divisor_read_exists w hy (op_pow_live w hq.2.1 ql)
  have ha := (count_read_counts w power.2).1
  have qy := (rpow_step w ql le).mp full
  obtain ⟨z,qv,ze⟩ := op_recurrence w hq full nq (am_one_right w (cd_axis w ha))
    qy (readings_unit w).1 prev power
  exact ⟨residue_symm (residue_add_multiple w one hq.1 hq.2.1 hv qv (an_swap w ze)),
    fun be => nq ⟨y,hy,am_move w qy am_refl am_refl (op_unit_read w power be)⟩⟩

/-- A second return at r^L = s, with s independent of r under
    multiplication, bounds x in σ(q^j)=r^x by the length alone. -/
theorem op_orbit_short {W K T V L : X} (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (hq : CountPrime Q e o q)
    (hs : rc_count Q e o s) (es : Smaller Q e o e s) (rs : ¬ CountDvd Q e o r s)
    (rr : am_mul Q e o r r t) (st : Within Q e o s t)
    (rv : rpow_at Q e o r L v) (sv : CongruentCount Q e o q s v)
    (full : rpow_at Q e o q j a) (power : DivisorRead Q e o a i b)
    (rx : rpow_at Q e o r x b) (le : IntrinsicSum Q j e l) (nj : ¬ SameRow Q j o)
    (lm : Within Q e o l m) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mm : IntrinsicSum Q m m K) (kk : IntrinsicSum Q K K T)
    (te : IntrinsicSum Q T e V) (vk : am_mul Q e o V K W) : Smaller Q e o x W := by
  have hk := count_add w hm hm mm
  have ht := count_add w hk hk kk
  have hw := count_mul w (rc_succ ht te) hk vk
  obtain ⟨be,ne⟩ := op_orbit_read w hq full power nj
  have nx : ¬ SameRow Q x o := fun xo =>
    ne ((rpow_zero_iff w (cd_axis w hr.1) xo).mp rx)
  refine (op_bound w hw (rpow_count rx)).resolve_left fun wx => ?_
  obtain ⟨N,Y,J,z,hn,nn,kn,xy,tn,jm,zx⟩ :=
    op_orbit_size w hm nm mm kk te vk (rpow_count rx) wx
  obtain ⟨R,_,rj,_⟩ := rpow_total w (cd_axis w hr.1) (count_add w ht hn tn)
  have rq := op_orbit_compare w hr hq full power rx le lm hm jm zx rj
  exact read_no_back w xy (op_orbit_limit w hr hq hs es rs rr st rv sv nx rx be
    hk hn nn kk tn rj rq kn)

#print axioms op_orbit_read
#print axioms op_orbit_short
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
