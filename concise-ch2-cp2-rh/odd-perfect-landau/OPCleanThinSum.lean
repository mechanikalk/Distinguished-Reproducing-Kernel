import OPCleanThinGap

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

variable {F C : X}

/-- If a prime power beyond the width divides two norms, it
    passes intact to the index sum. Dividing the scaled gap
    would put the full power in a positive gap below it. -/
theorem op_clean_thin_sum (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hf : rc_count Q e o F) (df : CountDvd Q e o d F)
    (pc : CountPrime Q e o c) (pow : rpow_at Q e o c h C) (cp : CountDvd Q e o c C)
    (mc : Smaller Q e o m C) (ym : IntrinsicSum Q y m z)
    (ha : OPNearHit Q e o F y z C a) (hb : OPNearHit Q e o F y z C b)
    (ab : ¬ SameRow Q a b) (sum : IntrinsicSum Q a b s) : CountDvd Q e o C s := by
  have hc := op_period_power_count w pc.1 pow
  obtain ⟨i,hi,miss,gap⟩ := op_clean_thin_gap w hc mc ym ha hb ab
  obtain ⟨x,u,n,fa,xx,ue,cn⟩ := ha.2.2.2
  obtain ⟨v,l,j,fb,vv,le,cj⟩ := hb.2.2.2
  have hx := count_mul w hf ha.1 fa
  have hv := count_mul w hf hb.1 fb
  have hs := count_add w ha.1 hb.1 sum
  have cx : ¬ CountDvd Q e o c x := fun hit =>
    pc.2.2.1 (op_near_unit w hx xx ue pc.1 hit (cd_trans w cp cn))
  have cv : ¬ CountDvd Q e o c v := fun hit =>
    pc.2.2.1 (op_near_unit w hv vv le pc.1 hit (cd_trans w cp cj))
  have free : ¬ CountDvd Q e o c F := fun cf => cx (cd_trans w cf ⟨a,ha.1,fa⟩)
  have cd : ¬ CountDvd Q e o c d := fun hit => free (cd_trans w hit df)
  obtain ⟨k,hk,fk⟩ := cd_mul w hf hi
  obtain ⟨t,ht,ft⟩ := cd_mul w hf hs
  obtain ⟨r,hr,kr⟩ := cd_mul w hk ht
  have xv := ag_distrib w sum fa fb ft
  have cr : CountDvd Q e o C r := by
    rcases gap with ai|bi
    · have ur := op_gap_difference w hx hk hv (ag_distrib w ai fa fk fb) (an_swap w xv) xx kr vv
      exact cd_diff w hc hr cn cj (bezout_translate w ur (an_swap w ue) (an_swap w le))
    have lr := op_gap_difference w hv hk hx (ag_distrib w bi fb fk fa) xv vv kr xx
    exact cd_diff w hc hr cj cn (bezout_translate w lr (an_swap w le) (an_swap w ue))
  have nk : ¬ CountDvd Q e o c k := by
    intro ck
    have nt : ¬ CountDvd Q e o c t := by
      rcases gap with ai|bi
      · exact op_clean_thin_split w two pc cd hv cv (ag_distrib w ai fa fk fb) xv ck
      exact op_clean_thin_split w two pc cd hx cx (ag_distrib w bi fb fk fa) (an_swap w xv) ck
    have ck' := op_power_cancel w pc pow ht hk nt (aq_comm w kr (cd_axis w ht)) cr
    exact miss (op_power_cancel w pc pow hf hi free fk ck')
  exact op_power_cancel w pc pow hf hs free ft (op_power_cancel w pc pow hk ht nk kr cr)

/-- A third hit would force the power into an index gap. -/
theorem op_clean_thin_three (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hf : rc_count Q e o F) (df : CountDvd Q e o d F)
    (pc : CountPrime Q e o c) (pow : rpow_at Q e o c h C) (cp : CountDvd Q e o c C)
    (mc : Smaller Q e o m C) (ym : IntrinsicSum Q y m z)
    (ha : OPNearHit Q e o F y z C a) (hb : OPNearHit Q e o F y z C b)
    (hg : OPNearHit Q e o F y z C g)
    (ab : ¬ SameRow Q a b) (ag : ¬ SameRow Q a g) (bg : ¬ SameRow Q b g) : False := by
  obtain ⟨s,as'⟩ := (an_group w).reversible.toProbeSum.total a b
  obtain ⟨t,at'⟩ := (an_group w).reversible.toProbeSum.total a g
  have cs := op_clean_thin_sum w two hf df pc pow cp mc ym ha hb ab as'
  have ct := op_clean_thin_sum w two hf df pc pow cp mc ym ha hg ag at'
  have hc := op_period_power_count w pc.1 pow
  obtain ⟨i,hi,miss,gap⟩ := op_clean_thin_gap w hc mc ym hb hg bg
  apply miss
  rcases gap with bi|gi
  · exact cd_diff w hc hi cs ct (bezout_translate w bi as' at')
  exact cd_diff w hc hi ct cs (bezout_translate w gi at' as')

#print axioms op_clean_thin_sum
#print axioms op_clean_thin_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
