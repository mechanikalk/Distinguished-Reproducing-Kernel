import BInReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f d i m x y : X}

/-- Every partial divisor sum of a row of counts is a count. -/
theorem bsz_div_scan (w : rw_marked Q e o f M D P)
    (counts : ∀ a b, rc_count Q e o a → ¬ SameRow Q a o → G a b → rc_count Q e o b)
    (read : BOScan Q e o G d m x) : rc_count Q e o x := by
  refine read (fun _ t => rc_count Q e o t) (fun _ _ _ to' => rc_null to') ?_
  rintro a b u v ha hu ab (⟨_,t,bt,ut⟩|⟨_,uv⟩)
  · exact count_add w hu (counts b t (rc_succ ha ab) (roc_live w ha ab) bt) ut
  exact count_move w hu uv

theorem bsz_div_count (w : rw_marked Q e o f M D P)
    (path : BORepeat Q e o (BAOnes Q e) i G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mx : G m x) : rc_count Q e o x := by
  refine path (fun _ H => ∀ a b, rc_count Q e o a → ¬ SameRow Q a o → H a b →
    rc_count Q e o b) ?_ ?_ m x hm nm mx
  · exact fun _ _ _ _ _ _ be => count_move w (count_one w) (am_rev be)
  exact fun _ _ _ counts _ _ _ _ _ read => bsz_div_scan w counts read

/-- The previous entry is the final summand in the next divisor scan. -/
theorem bsz_div_le (w : rw_marked Q e o f M D P)
    (path : BORepeat Q e o (BAOnes Q e) i G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mx : G m x) (my : BODiv Q e o G m y) : Within Q e o x y := by
  have data := (bo_layer w (ba_ones w) path).2
  obtain ⟨v,a,ha,am',read⟩ := (bin_data w data).1 m hm nm
  have hv := bsz_div_scan w (fun _ _ => bsz_div_count w path) read
  exact ⟨v,hv,bin_add w data hm nm mx ⟨a,ha,am',read⟩ my⟩

/-- The all-ones row factors at every prime power. The same property
    persists through each full divisor sum. -/
theorem bsz_div_factor (w : rw_marked Q e o f M D P)
    (path : BORepeat Q e o (BAOnes Q e) i G) : BBFactors Q e o G := by
  refine (path (fun _ H => BOData Q e o H ∧ H e e ∧ BBFactors Q e o H) ?_ ?_).2.2
  · intro _ _
    refine ⟨ba_ones w,am_refl,?_⟩
    intro p k d m n x y z _ _ _ _ _ xe ye ze
    exact am_move w am_one_left (am_rev xe) am_refl (am_trans ye (am_rev ze))
  rintro _ _ H ⟨data,unit,fac⟩ _
  exact ⟨bo_repeat_data w data,bo_initial w (cd_self w (count_one w)) unit,
    bsp_factor_pass w data unit fac⟩

#print axioms bsz_div_scan
#print axioms bsz_div_count
#print axioms bsz_div_le
#print axioms bsz_div_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
