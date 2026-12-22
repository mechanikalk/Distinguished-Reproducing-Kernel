import OPSilentStep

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

/-- Starting with the unit in the factorial of two, keep k odd
    and increase by one the number of copies of k in the exponent. -/
theorem op_silent_far (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (hh : rc_count Q e o h) :
    ∃ k m a f' u l' p, rc_count Q e o k ∧ (¬ CountDvd Q e o d k) ∧
      am_mul Q e o d k m ∧ OPFact Q e o m f' ∧ OPSilent Q e o a ∧ CountDvd Q e o a f' ∧
      am_mul Q e o h k u ∧ rpow_at Q e o a t l' ∧ rpow_at Q e o d u p ∧ Within Q e o p l' := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  refine rc_induct hh (fun h => ∃ k m a f' u l' p, rc_count Q e o k ∧
    (¬ CountDvd Q e o d k) ∧ am_mul Q e o d k m ∧ OPFact Q e o m f' ∧
    OPSilent Q e o a ∧ CountDvd Q e o a f' ∧ am_mul Q e o h k u ∧
    rpow_at Q e o a t l' ∧ rpow_at Q e o d u p ∧ Within Q e o p l') ?_ ?_
  · intro i io
    obtain ⟨f',fact⟩ := op_fact_exists w hd
    have unit := op_silent_unit w
    have sq := rpow_succ (rpow_one w (cd_axis w one)) two (show am_mul Q e o e e e from am_one_left)
    exact ⟨e,d,e,f',i,e,e,one,op_silent_odd w two unit,am_one_right w (cd_axis w hd),fact,
      unit,⟨f',(op_row_counts w fact).2,am_one_left⟩,am_one_right w (cd_axis w (rc_null io)),
      rpow_succ sq three am_one_left,rpow_null (cd_axis w hd) io am_refl,
      o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  rintro h v hh' ⟨k,m,a,f',u,l',p,hk,ok,dk,fact,ha,af,hu,cube,low,pl⟩ he
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,hi,ka⟩ := cd_mul w hk ha.1
  obtain ⟨j,dd⟩ := plus a a
  obtain ⟨s,je⟩ := plus j e
  have hj := count_add w ha.1 ha.1 dd
  have hs := rc_succ hj je
  obtain ⟨n,hn,ks⟩ := cd_mul w hk hs
  obtain ⟨b,_,kj⟩ := cd_mul w hk hj
  have db := (ri_double w two).mpr (ag_distrib w dd ka ka kj)
  have bk := ag_distrib w je kj (am_one_right w (cd_axis w hk)) ks
  have odd : ¬ CountDvd Q e o d n := fun hit => ok (cd_diff w hd hk ⟨i,hi,db⟩ hit bk)
  obtain ⟨r,_,dn⟩ := cd_mul w hd hn
  obtain ⟨x,_,first,_⟩ := rpow_total w (cd_axis w ha.1) hs
  obtain ⟨y,_,second,_⟩ := rpow_total w (cd_axis w hd) hi
  obtain ⟨c,_,mul⟩ := cd_mul w (op_period_power_count w ha.1 first) (op_period_power_count w hd second)
  obtain ⟨g,b',fact',silent,bg,cb⟩ := op_silent_step w two three four hk ok dk fact ha af
    ka dd je ks dn first second mul
  obtain ⟨z,hz,vn⟩ := cd_mul w (rc_succ hh' he) hn
  obtain ⟨m',_,last,_⟩ := rpow_total w (cd_axis w silent.1) ht
  obtain ⟨p',_,high,_⟩ := rpow_total w (cd_axis w hd) hz
  exact ⟨n,r,b',g,z,m',p',hn,odd,dn,fact',silent,bg,vn,last,high,
    op_silent_size w two three hk ha.1 ha.2.1 ka dd je ks cube hh' hu low pl
      first second mul silent.1 cb he vn high last⟩

#print axioms op_silent_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
