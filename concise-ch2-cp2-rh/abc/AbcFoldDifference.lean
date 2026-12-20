import AbcLiftLaws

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

/-- The difference of the two powers belongs to the image of b.
    The spacing comparison bounds the same quotient by d c^(d-1). -/
theorem abc_fold_difference (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (ab : IntrinsicSum Q a b c) (ht : rc_count Q e o t) (td : IntrinsicSum Q t e d)
    (ax : rpow_at Q e o a d x) (cz : rpow_at Q e o c d z)
    (ct : rpow_at Q e o c t v) (dv : am_mul Q e o d v u) :
    ∃ y q, rc_count Q e o y ∧ (¬ SameRow Q y o) ∧ IntrinsicSum Q x y z ∧
      rc_count Q e o q ∧ (¬ SameRow Q q o) ∧ am_mul Q e o b q y ∧ Within Q e o q u := by
  have hc := count_add w ha hb ab
  have hu := count_mul w (rc_succ ht td) (abc_power_count w hc ct) dv
  have nc := abc_add_live w ha hb na ab
  obtain ⟨y,hy,ny,xy⟩ := abc_power_strict w ha na hc nc ⟨b,hb,nb,ab⟩ (roc_live w ht td) ax cz
  have ac := residue_add_multiple w ha hb nb (count_one w) (am_one_right w (cd_axis w hb)) ab
  obtain ⟨q,hq,bq⟩ := residue_gap_dvd w hb hy xy (abc_fold_modpow w hb nb ac ax cz)
  refine ⟨y,q,hy,ny,xy,hq,fun qo => ny ((am_zero w bq).mpr (.inr qo)),bq,?_⟩
  obtain ⟨U,_,ub⟩ := cd_mul w hu hb
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨T,xU⟩ := plus x U
  obtain ⟨g,hg,zg⟩ := abc_span_bernoulli w hb ha ab ht td ax cz ct dv ub xU
  obtain ⟨l,yg⟩ := plus y g
  have xl := az_rotate w xy yg zg
  have lU := (an_group w).cancel xl xU am_refl
  refine (abc_order w hq hu).resolve_right ?_
  intro uq
  exact read_no_back w ((abc_dilate w hu hq hb nb (aq_comm w ub (cd_axis w hb)) bq).mp uq)
    ⟨g,hg,(ag_rows w am_refl am_refl lU).mp yg⟩

theorem abc_fold_divides (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (nd : ¬ SameRow Q d o) (ax : rpow_at Q e o a d x) :
    CountDvd Q e o a x := by
  obtain ⟨k,hk,kd⟩ := (rc_cases (rpow_count ax)).resolve_left nd
  obtain ⟨y,_,ay,_⟩ := rpow_total w (cd_axis w ha) hk
  exact ⟨y,abc_power_count w ha ay,(rpow_step w ay kd).mp ax⟩

#print axioms abc_fold_difference
#print axioms abc_fold_divides
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
