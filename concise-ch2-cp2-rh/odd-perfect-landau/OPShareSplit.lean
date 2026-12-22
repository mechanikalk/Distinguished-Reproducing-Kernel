import OPSharePerfect

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z W V B C : X}

/-- Split u between the two readings. The remaining product is
    p^k, so each remainder is a power and its two exponents add to k. -/
theorem op_share_split (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (hu : rc_count Q e o u) (pu : ¬ CountDvd Q e o p u)
    (hW : rc_count Q e o W) (hV : rc_count Q e o V)
    (ua : am_mul Q e o u a n) (WV : am_mul Q e o W V n) :
    ∃ g v b i B C, rc_count Q e o g ∧ rc_count Q e o v ∧ am_mul Q e o g v u ∧
      IntrinsicSum Q b i k ∧ rpow_at Q e o p b B ∧ rpow_at Q e o p i C ∧
      am_mul Q e o g B W ∧ am_mul Q e o v C V := by
  have nu : ¬ SameRow Q u o := fun uo => pu (cd_zero w hp.1 uo)
  obtain ⟨g,v,hg,hv,gv,⟨B,hB,gB⟩,C,hC,vC⟩ :=
    op_strip_factor w hu hW hV WV ⟨a,op_period_power_count w hp.1 pow,ua⟩
  obtain ⟨s,_,bs⟩ := cd_mul w hB hC
  have sa := (am_cancel w nu (aq_quad w gB vC gv bs WV) ua).mpr am_refl
  have bc := am_move w bs am_refl am_refl sa
  obtain ⟨b,pb⟩ := op_local_factor w hp pow hB ⟨C,hC,bc⟩
  obtain ⟨i,pi'⟩ := op_local_factor w hp pow hC ⟨B,hB,aq_comm w bc (cd_axis w hC)⟩
  obtain ⟨j,bi⟩ := (an_group w).reversible.toProbeSum.total b i
  have jk := tally_unique w (hit_weight w p)
    ((multiplicity_power w hp (rpow_add w pb pi' bi bc) p).1 am_refl)
    ((multiplicity_power w hp pow p).1 am_refl)
  exact ⟨g,v,b,i,B,C,hg,hv,gv,(ag_rows w am_refl am_refl jk).mp bi,pb,pi',gB,vC⟩

/-- A prime of u present in the first reading misses its p-power.
    It therefore divides the part of u removed with that reading. -/
theorem op_share_hit (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pu : ¬ CountDvd Q e o p u)
    (hr : CountPrime Q e o r) (ru : CountDvd Q e o r u)
    (hg : rc_count Q e o g) (gv : am_mul Q e o g v u)
    (pb : rpow_at Q e o p b B) (gB : am_mul Q e o g B W) (rW : CountDvd Q e o r W) :
    CountDvd Q e o r g ∧ (¬ SameRow Q g o) ∧ ¬ SameRow Q g e := by
  have pr : ¬ SameRow Q p r := fun eq => pu (cd_move w ru (am_rev eq) am_refl)
  have rg := (count_euclid w hr hg (op_period_power_count w hp.1 pb) gB rW).resolve_right
    fun hit => (multiplicity_support w hr ((multiplicity_power w hp pb r).2 pr)).mp hit am_refl
  refine ⟨rg,fun go => pu (cd_zero w hp.1 ((am_zero w gv).mpr (.inl go))),?_⟩
  intro ge
  obtain ⟨x,hx,rx⟩ := cd_move w rg am_refl ge
  exact hr.2.2.1 (factor_one w hr.1 hx rx).1

/-- Removing a nonunit factor lowers the power-of-two bound by one step. -/
theorem op_share_half (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (hv : rc_count Q e o v)
    (gv : am_mul Q e o g v u) (ne : ¬ SameRow Q g e) (jt : IntrinsicSum Q j e t)
    (prev : rpow_at Q e o d j y) (full : rpow_at Q e o d t z) (low : Within Q e o u z) :
    Within Q e o v y := by
  have hd := rc_succ (count_one w) two
  obtain ⟨i,hi,ie⟩ := (rc_cases hg).resolve_left ng
  have ni : ¬ SameRow Q i o := fun io => ne (am_rev ((rc_add_zero w io).mp (an_swap w ie)))
  have dg := op_many_succ w (show Smaller Q e o e g from ⟨i,hi,ni,an_swap w ie⟩) two
  obtain ⟨x,_,dv⟩ := cd_mul w hd hv
  have xu := op_within_mul w hv dg (aq_comm w dv (cd_axis w hv)) (aq_comm w gv (cd_axis w hv))
  exact op_limit_cancel w hd (roc_live w (count_one w) two) hv (op_period_power_count w hd prev)
    dv ((rpow_step w prev jt).mp full) (within_trans w xu low)

#print axioms op_share_split
#print axioms op_share_hit
#print axioms op_share_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
