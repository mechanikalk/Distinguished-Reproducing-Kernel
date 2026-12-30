import OPQuinShared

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

/-- A prime shared by the nonsquare factor and its complement has
    to reach the multiplier. Neither the linear factor nor the
    opposite half of the geometric reading can supply it. -/
theorem op_quin_part {U V Z H I : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : CountPrime Q e o p)
    (pj : rpow_at Q e o p j y) (je : IntrinsicSum Q j e H)
    (half : DivisorRead Q e o y i V) (py : am_mul Q e o p y x)
    (xe : IntrinsicSum Q x e Z) (vz : am_mul Q e o V Z b)
    (hU : rc_count Q e o U) (ub : am_mul Q e o U b z) (mm : IntrinsicSum Q m m z)
    (base : DivisorRead Q e o m I v)
    (om : ¬ CountDvd Q e o d m) (ov : ¬ CountDvd Q e o d v)
    (dn : CountDvd Q e o d n) (hc : rc_count Q e o c)
    (nc : am_mul Q e o n c Z) (cop : CountCoprime Q e o n c)
    (miss : ∀ a, rc_count Q e o a → am_mul Q e o a a c → False) :
    ∃ q, CountPrime Q e o q ∧ CountDvd Q e o q c ∧ CountDvd Q e o q U := by
  have hd := rc_succ (count_one w) two
  have hv := (count_read_counts w half.2).2.2
  obtain ⟨r,hr,dr⟩ := dn
  have hn := count_mul w hd hr dr
  obtain ⟨g,hg,uv⟩ := cd_mul w hU hv
  obtain ⟨l,_,gn⟩ := cd_mul w hg hn
  obtain ⟨s,hs,gr⟩ := cd_mul w hg hr
  obtain ⟨a,_,sc⟩ := cd_mul w hs hc
  have lc := am_compose w gn nc (am_compose w uv vz ub)
  have ss := ag_distrib w ((ri_double w two).mp dr) gr gr gn
  have aa := ad_right w (an_group w) ss sc sc lc
  have cm := am_move w (aq_comm w sc (cd_axis w hc)) am_refl am_refl
    (ri_half_unique w aa mm am_refl)
  obtain ⟨q,hq,qc,qs⟩ := op_quin_shared w two base om ov hc hs cm miss
  have qr : ¬ CountDvd Q e o q r := fun hit => hq.2.2.1
    (cop q hq.1 (cd_trans w hit ⟨d,hd,aq_comm w dr (cd_axis w hr)⟩) qc)
  have qg := (count_euclid w hq hg hr gr qs).resolve_right qr
  refine ⟨q,hq,qc,(count_euclid w hq hU hv uv qg).resolve_right ?_⟩
  intro qv
  have back := (op_power_hit w hp hq pj half py je).1.mpr (.inr qv)
  have zd := residue_add_right w hq.1 hq.2.1 back (count_one w) xe two
  obtain ⟨a',ha',qa⟩ := residue_dvd_transport w hq.1 zd
    (cd_trans w qc ⟨n,hn,aq_comm w nc (cd_axis w hc)⟩)
  have one := (factor_two w hq.1 ha' two qa).resolve_left hq.2.2.1
  have dq := am_congr w qa (am_one_right w (cd_axis w hq.1)) am_refl one
  exact om (cd_move w (cd_trans w qc ⟨s,hs,cm⟩) (am_rev dq) am_refl)

#print axioms op_quin_part
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
