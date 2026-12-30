import OPWeightCorrection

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

/-- A full odd prime power has j(q−1) at least j+1. -/
theorem op_weight_step_bound (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e i) (hq : CountPrime Q e o q)
    (odd : ¬ CountDvd Q e o i q) (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o)
    (hl : rc_count Q e o l) (le : IntrinsicSum Q l e q)
    (je : IntrinsicSum Q j e h) (jl : am_mul Q e o j l a) :
    Within Q e o h a := by
  have hi := rc_succ (count_one w) two
  have nl : ¬ SameRow Q l o := fun lo =>
    hq.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  have il := divisor_within w hi nl (residue_gap_dvd w hi hl (an_swap w le)
    (residue_symm (op_odd w two hq.1 odd)))
  obtain ⟨z,hz,ze⟩ := (rc_cases hj).resolve_left nj
  obtain ⟨p,jj⟩ := (an_group w).reversible.toProbeSum.total j j
  have hp := (op_shift w je jj).mpr (show Within Q e o e j from ⟨z,hz,an_swap w ze⟩)
  exact within_trans w hp (op_within_mul w hj il
    (aq_comm w ((ri_double w two).mpr jj) (cd_axis w hj)) jl)

/-- Every nonempty numerator dominates its denominator.
    This estimate is independent of the cycle equations. -/
theorem op_weight_order (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e i) (odd : ¬ CountDvd Q e o i x)
    (scan : OPWeightScan Q e o r x d u) :
    rc_count Q e o d ∧ rc_count Q e o u ∧ (SameRow Q u o ∨ Within Q e o d u) := by
  refine scan (fun z g v => (¬ CountDvd Q e o i z) →
    rc_count Q e o g ∧ rc_count Q e o v ∧ (SameRow Q v o ∨ Within Q e o g v)) ?_ ?_ ?_ odd
  · exact fun _ _ _ => ⟨count_one w,rc_null am_refl,.inl am_refl⟩
  · rintro z m q j b g v ⟨_,_,hm,_,y,h,_,power,ym⟩ _ ih oz
    exact ih (fun im => oz (cd_trans w im ⟨y,(count_read_counts w power.2).1,
      aq_comm w ym (cd_axis w hm)⟩))
  rintro z m q j b g v l h a d' n p s ⟨hq,nj,hm,_,y,c,full,power,ym⟩
    _ ih hl le je jl hg ag hv np oz
  have hy := (count_read_counts w power.2).1
  obtain ⟨hg',hv',_⟩ := ih (fun im => oz (cd_trans w im ⟨y,hy,aq_comm w ym (cd_axis w hm)⟩))
  have qy := (multiplicity_support w hq ((multiplicity_power w hq full q).1 am_refl)).mpr nj
  have oq : ¬ CountDvd Q e o i q := fun iq => oz (cd_trans w (cd_trans w iq qy) ⟨m,hm,ym⟩)
  have hj := rpow_count full
  have hh := rc_succ hj je
  have hn := count_mul w (count_mul w hj hl jl) hg' ag
  have hp := count_mul w hh hv' hv
  have ha := op_weight_step_bound w two hq oq hj nj hl le je jl
  exact ⟨count_mul w hh hg' hg,count_add w hn hp np,
    .inr (op_target_bound w hg' ha hg ag ⟨p,hp,np⟩)⟩

#print axioms op_weight_step_bound
#print axioms op_weight_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
