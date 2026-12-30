import OPCoverRows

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

variable {S : X → Prop}

/-- Remove input rows in any order. Multiply their returned rows,
    retaining all turn choices and all representatives of each input. -/
theorem op_cover_inputs (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x c) (ck : IntrinsicSum Q c e k)
    (prod : OPRowProduct Q e o S a u) (sub : ∀ t, S t → Within Q e o t x)
    (ka : rpow_at Q e o k a l) :
    ∃ v, rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ Within Q e o v l ∧
      ∀ t j r, S t → Turn Q e o j → OPColumnReturn Q e j t r → CountDvd Q e o r v := by
  have hk := rc_succ (count_mul w hx hx xx) ck
  refine op_row_induct prod (fun U i _ => (∀ t, U t → Within Q e o t x) →
    ∀ y, rpow_at Q e o k i y →
    ∃ v, rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ Within Q e o v y ∧
      ∀ t j r, U t → Turn Q e o j → OPColumnReturn Q e j t r → CountDvd Q e o r v)
    ?_ ?_ sub l ka
  · intro U i _ empty io _ _ y ky
    have ye := (rpow_zero_iff w (cd_axis w hk) io).mp ky
    exact ⟨e,count_one w,am_one_live w,
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ye)⟩,
      fun t _ _ hit => (empty t hit).elim⟩
  intro U V b i j _ _ hit hb drop rest ih ij _ bound y ky
  obtain ⟨d,_,kd,_⟩ := rpow_total w (cd_axis w hk) (op_row_counts w rest).1
  obtain ⟨v,hv,nv,vd,all⟩ := ih (fun t vt => bound t ((drop t).mp vt).1) d kd
  obtain ⟨g,hg,bb⟩ := cd_mul w hb hb
  obtain ⟨n,ge⟩ := (an_group w).reversible.toProbeSum.total g e
  have hn := rc_succ hg ge
  obtain ⟨m,hm,nv'⟩ := cd_mul w hn hv
  have bx := bound b hit
  have nk := (op_shift w (an_swap w ge) (an_swap w ck)).mpr (op_mul_limits w hx hb bx bx bb xx)
  refine ⟨m,hm,aq_live w nv' (roc_live w hg ge) nv,
    op_mul_limits w hk hv nk vd nv' ((rpow_step w kd ij).mp ky),?_⟩
  intro t j' r ut turn ret
  rcases hs_row_cases w t b with tb|diff
  · have ht := count_move w hb (am_rev tb)
    have tt := am_move w bb (am_rev tb) (am_rev tb) am_refl
    have nr := (op_column_return w turn ht tt ge r).mp ret
    exact ⟨v,hv,am_move w nv' nr am_refl am_refl⟩
  exact cd_trans w (all t j' r ((drop t).mpr ⟨ut,diff⟩) turn ret)
    ⟨n,hn,aq_comm w nv' (cd_axis w hv)⟩

#print axioms op_cover_inputs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
