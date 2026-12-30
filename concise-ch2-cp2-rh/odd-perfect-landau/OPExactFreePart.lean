import OPExactAdjust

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


/-- A positive count congruent to g modulo g² contains exactly
    the prescribed factor. Any common divisor p of the quotient
    and g would put gp into g itself. -/
theorem op_exact_free_part (w : rw_marked Q e o f M D P)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (gg : am_mul Q e o g g s) (nn : ¬ SameRow Q n o)
    (same : CongruentCount Q e o s n g) :
    ∃ t, rc_count Q e o t ∧ (¬ SameRow Q t o) ∧
      am_mul Q e o g t n ∧ CountCoprime Q e o t g := by
  have low := crt_restrict w hg ng ⟨g,hg,gg⟩ same
  obtain ⟨t,ht,gt⟩ := residue_dvd_transport w hg (residue_symm low) (cd_self w hg)
  refine ⟨t,ht,fun to' => nn ((am_zero w gt).mpr (.inr to')),gt,?_⟩
  intro p hp pt pg
  have np : ¬ SameRow Q p o := by
    obtain ⟨_,_,prod⟩ := pg
    exact fun po => ng ((am_zero w prod).mpr (.inl po))
  obtain ⟨v,hv,gp⟩ := cd_mul w hg hp
  have vs := op_pair_dvd w hp hg (cd_self w hg) pg gp gg
  have vn := op_pair_dvd w hp ht (cd_self w hg) pt gp gt
  have vg := residue_dvd_transport w hv (crt_restrict w hv (aq_live w gp ng np) vs same) vn
  obtain ⟨j,hj,pj⟩ := op_unscale w ng hp gp (am_one_right w (cd_axis w hg)) vg
  exact (factor_one w hp hj pj).1

#print axioms op_exact_free_part
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
