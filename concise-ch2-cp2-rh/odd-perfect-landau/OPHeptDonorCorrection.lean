import OPHeptDonorMultiple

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
variable {F S T J : X}

/-- With h+1=q the square reading equals h(q+2)+3.
    Substituting 4·7·h for three in this reading gives h(q+30).
    The prime r misses h since it misses three. -/
theorem op_hept_shift_dvd (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l T)
    (hr : CountPrime Q e o r) (hq : CountPrime Q e o q)
    (miss : ¬ CountDvd Q e o r t) (hh : rc_count Q e o h) (he : IntrinsicSum Q h e q)
    (vv : am_mul Q e o T h v) (qe : IntrinsicSum Q q e p)
    (qp : am_mul Q e o q p m) (me : IntrinsicSum Q m e z)
    (fr : am_mul Q e o T r z) (lu : am_mul Q e o l v u) (eq : CongruentCount Q e o r t u)
    (lb : am_mul Q e o l T b) (bd : IntrinsicSum Q b d k) (qk : IntrinsicSum Q q k g) :
    CountDvd Q e o r g := by
  have law := an_group w
  have hd := rc_succ (count_one w) two
  have prime := op_seven_prime w two three four seven
  have hb := count_mul w (rc_succ (rc_succ hd three) four) prime.1 lb
  have hg := count_add w hq.1 (count_add w hb hd bd) qk
  have bh := am_compose w lb vv lu
  have free : ¬ CountDvd Q e o r h := fun rh => miss (residue_dvd_transport w hr.1
    (residue_symm eq) (cd_trans w rh ⟨b,hb,aq_comm w bh (cd_axis w hh)⟩))
  have hp := rc_succ hq.1 qe
  obtain ⟨x,pe⟩ := law.reversible.toProbeSum.total p e
  obtain ⟨a,_,hp'⟩ := cd_mul w hh hp
  obtain ⟨c,hc,hx⟩ := cd_mul w hh (rc_succ hp pe)
  obtain ⟨n,_,hn⟩ := cd_mul w hh hg
  have ah := ag_distrib w pe hp' (am_one_right w (cd_axis w hh)) hx
  have ap := ad_right w law he hp' am_one_left qp
  have cd := bezout_translate w (az_rotate w he two qe) ah ap
  have ct := az_rotate w cd three me
  have xb := bezout_translate w (an_swap w bd) (az_rotate w qe two pe) qk
  have cu := ag_distrib w xb hx (aq_comm w bh (cd_axis w hh)) hn
  have zn := residue_add_right w hr.1 hr.2.1 eq hc (an_swap w ct) (an_swap w cu)
  have rn := residue_dvd_transport w hr.1 zn ⟨T,prime.1,aq_comm w fr (cd_axis w hr.1)⟩
  exact (count_euclid w hr hh hg hn rn).resolve_left free

#print axioms op_hept_shift_dvd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
