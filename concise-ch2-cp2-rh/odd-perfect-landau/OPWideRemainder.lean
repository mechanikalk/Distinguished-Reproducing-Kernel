import OPColumnMeasures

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

/-- Divide the step index j by q. Keep the remainder on the
    same step, inside the prescribed fraction of the input. -/
theorem op_wide_remainder (w : rw_marked Q e o f M D P)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (hj : rc_count Q e o j) (gj : am_mul Q e o g j x)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (bq : am_mul Q e o b q v) (vj : Within Q e o v j) :
    ∃ y s u, rc_count Q e o y ∧ CountDvd Q e o g y ∧ rc_count Q e o s ∧
      IntrinsicSum Q s y x ∧ CountDvd Q e o q s ∧ am_mul Q e o b y u ∧
      Smaller Q e o u x ∧ Smaller Q e o y x ∧ (SameRow Q q e → SameRow Q y o) := by
  obtain ⟨k,r,hk,hr,rq,m,qk,mr⟩ := residue_exists w hj hq nq
  obtain ⟨s,hs,gs⟩ := cd_mul w hg (count_mul w hq hk qk)
  obtain ⟨y,hy,gr⟩ := cd_mul w hg hr
  obtain ⟨t,ht,kg⟩ := cd_mul w hk hg
  obtain ⟨a,ha,br⟩ := cd_mul w hb hr
  obtain ⟨u,hu,ga⟩ := cd_mul w hg ha
  obtain ⟨l,_,bg⟩ := cd_mul w hb hg
  have bu := op_reassociate w bg gr (am_compose w (aq_comm w bg (cd_axis w hg)) br ga)
  have av := op_growth_three_scale w hb nb rq br bq
  have aj := (op_bound w hj ha).resolve_left (fun ja => read_no_back w av (within_trans w vj ja))
  have ux := op_growth_three_scale w hg ng aj ga gj
  obtain ⟨c,hc,ce⟩ := (rc_cases hb).resolve_left nb
  have yu := op_within_mul w hy (show Within Q e o e b from ⟨c,hc,an_swap w ce⟩)
    (am_one_right w (cd_axis w hy)) (aq_comm w bu (cd_axis w hy))
  refine ⟨y,s,u,hy,⟨r,hr,gr⟩,hs,ag_distrib w mr gs gr gj,
    ⟨t,ht,op_reassociate w qk kg (aq_comm w gs (cd_axis w (count_mul w hq hk qk)))⟩,bu,ux,
    op_limit_strict w hy (count_mul w hg hj gj) yu ux,?_⟩
  intro qe
  rcases rc_cases hr with ro|⟨m',hm',me⟩
  · exact (am_zero w gr).mpr (.inr ro)
  exact (read_no_back w rq ⟨m',hm',(ag_rows w (am_rev qe) am_refl am_refl).mp
    (an_swap w me)⟩).elim

#print axioms op_wide_remainder
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
