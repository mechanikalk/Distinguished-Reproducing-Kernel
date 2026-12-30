import OPResidueSmall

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


/-- Strict comparison in the base only needs a nonzero upper
    base and positive exponent. -/
theorem op_residue_grow (w : rw_marked Q e o f M D P)
    (hy : rc_count Q e o y) (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o)
    (yu : Smaller Q e o y u) (nh : ¬ SameRow Q h o)
    (ya : rpow_at Q e o y h a) (ub : rpow_at Q e o u h b) : Smaller Q e o a b := by
  obtain ⟨k,hk,ke⟩ := (rc_cases (rpow_count ya)).resolve_left nh
  obtain ⟨i,_,yi,_⟩ := rpow_total w (cd_axis w hy) hk
  obtain ⟨j,_,uj,_⟩ := rpow_total w (cd_axis w hu) hk
  have hj := op_period_power_count w hu uj
  obtain ⟨z,_,yj⟩ := cd_mul w hy hj
  have az := op_within_mul w hy (op_pow_base w hy yi uj
    (by obtain ⟨x,hx,_,yx⟩ := yu; exact ⟨x,hx,yx⟩)) ((rpow_step w yi ke).mp ya) yj
  exact op_limit_strict w (op_period_power_count w hy ya) (op_period_power_count w hu ub) az
    (op_growth_three_scale w hj (op_pow_live w nu uj) yu (aq_comm w yj (cd_axis w hj))
      (aq_comm w ((rpow_step w uj ke).mp ub) (cd_axis w hj)))

/-- uX = yB. If X returns at one and B returns at h, then the
    same exponent identifies u and y after raising. As y < u,
    the gap between those two powers is a positive multiple of r. -/
theorem op_residue_gap (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o) (yu : Smaller Q e o y u)
    (hx : rc_count Q e o x) (xe : CongruentCount Q e o r x e)
    (ux : am_mul Q e o u x n) (ys : am_mul Q e o y s n)
    (nh : ¬ SameRow Q h o) (ya : rpow_at Q e o y h a) (ub : rpow_at Q e o u h b)
    (sh : rpow_at Q e o s h t) (te : CongruentCount Q e o r t e) :
    CongruentCount Q e o r a b ∧
      ∃ g, rc_count Q e o g ∧ (¬ SameRow Q g o) ∧ IntrinsicSum Q a g b ∧
        CountDvd Q e o r g ∧ Smaller Q e o r b := by
  have ha := op_period_power_count w hy ya
  have hb := op_period_power_count w hu ub
  obtain ⟨i,_,xi,_⟩ := rpow_total w (cd_axis w hx) (rpow_count ya)
  obtain ⟨j,_,bi⟩ := cd_mul w hb (op_period_power_count w hx xi)
  have nj := (rpow_product w ux ub xi).mpr bi
  have ar := residue_mul w hr.1 hr.2.1 (residue_of_row w hr.1 hr.2.1 ha am_refl)
    te ((rpow_product w ys ya sh).mp nj) (am_one_right w (cd_axis w ha))
  have br := residue_mul w hr.1 hr.2.1 (residue_of_row w hr.1 hr.2.1 hb am_refl)
    (op_unit_power w hr xe xi) bi (am_one_right w (cd_axis w hb))
  have ab := residue_trans w hr.1 (residue_symm ar) br
  obtain ⟨g,hg,ng,ag⟩ := op_residue_grow w hy hu nu yu nh ya ub
  have rg := residue_gap_dvd w hr.1 hg ag ab
  exact ⟨ab,g,hg,ng,ag,rg,op_limit_strict w hr.1 hb (divisor_within w hr.1 ng rg)
    ⟨a,ha,op_pow_live w ny ya,an_swap w ag⟩⟩

#print axioms op_residue_grow
#print axioms op_residue_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
