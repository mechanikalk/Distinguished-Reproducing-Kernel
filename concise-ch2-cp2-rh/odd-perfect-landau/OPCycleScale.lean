import OPCycleBack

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

/-- From 6p < 7A and 2m=(p+1)A, scale by p and compare the
    doubled rows before scaling once more to 3p³ < 7n. -/
theorem op_cycle_scale (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (six : IntrinsicSum Q t t i) (seven : IntrinsicSum Q i e y)
    (hp : CountPrime Q e o p) (ha : rc_count Q e o a)
    (hx : rc_count Q e o x) (pe : IntrinsicSum Q p e q) (xx : IntrinsicSum Q x x q)
    (ax : am_mul Q e o a x m) (pm : am_mul Q e o p m n)
    (ip : am_mul Q e o i p g) (ya : am_mul Q e o y a h) (gh : Smaller Q e o g h)
    (pp : am_mul Q e o p p b) (bp : am_mul Q e o b p c)
    (tc : am_mul Q e o t c j) (yn : am_mul Q e o y n l) :
    Smaller Q e o j l := by
  have law := an_group w
  have hi := count_add w ht ht six
  have hy := rc_succ hi seven
  have hb := count_mul w hp.1 hp.1 pp
  have hm := count_mul w ha hx ax
  obtain ⟨v,hv,pa⟩ := cd_mul w hp.1 ha
  obtain ⟨z,mm⟩ := law.reversible.toProbeSum.total m m
  have qz : am_mul Q e o q a z := by
    obtain ⟨k,ka,_⟩ := am_total w (cd_axis w (rc_succ hp.1 pe)) a
    have mk := ad_right w law xx (aq_comm w ax (cd_axis w hx)) (aq_comm w ax (cd_axis w hx)) ka
    exact am_move w ka am_refl am_refl (law.single mk mm)
  have va := ad_right w law pe pa am_one_left qz
  obtain ⟨r,_,ib⟩ := cd_mul w hi hb
  obtain ⟨s,_,yv⟩ := cd_mul w hy hv
  have gp := am_compose w ip pp ib
  have hp' := am_compose w ya (aq_comm w pa (cd_axis w ha)) yv
  have rs := op_growth_three_scale w hp.1 hp.2.1 gh (aq_comm w gp (cd_axis w hp.1))
    (aq_comm w hp' (cd_axis w hp.1))
  obtain ⟨u,_,tb⟩ := cd_mul w ht hb
  obtain ⟨k,_,ym⟩ := cd_mul w hy hm
  obtain ⟨f',_,yz⟩ := cd_mul w hy (count_add w hm hm mm)
  have uu := ad_right w law six tb tb ib
  have kk := ag_distrib w mm ym ym yz
  obtain ⟨v',ku'⟩ := law.reversible.toProbeSum.total k u
  have uk := (op_bound w (count_mul w hy hm ym) (count_mul w ht hb tb)).resolve_left (fun ku =>
    read_no_back w rs (within_trans w (op_within_mul w hy ⟨a,ha,va⟩ yv yz)
      (within_trans w ((op_shift w kk ku').mpr ku) ((op_shift w (an_swap w ku') uu).mpr ku))))
  have up := am_compose w tb bp tc
  have kp := am_compose w ym (aq_comm w pm (cd_axis w hm)) yn
  exact op_growth_three_scale w hp.1 hp.2.1 uk (aq_comm w up (cd_axis w hp.1))
    (aq_comm w kp (cd_axis w hp.1))

#print axioms op_cycle_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
