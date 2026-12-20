import AbcSmoothTwo
import AbcSmoothOddStep

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p d i t j y n : X}

/-- Match the neighbor n of the odd power with the same neighbor l
    of the prime. If l were a proper divisor of n, both n and the gap
    from l to n would be divisible by 2l, forcing 2l to divide l. -/
theorem abc_smooth_odd_equal (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e d)
    (odd : ¬ CountDvd Q e o d p) (hi : rc_count Q e o i)
    (ii : IntrinsicSum Q i i t) (tj : IntrinsicSum Q t e j)
    (pj : rpow_at Q e o p j y) (support : AbcSmooth Q e o d n)
    (adj : IntrinsicSum Q y e n ∨ IntrinsicSum Q e n y) : SameRow Q p y := by
  have group := an_group w
  have pair : ∃ l, rc_count Q e o l ∧ (¬ SameRow Q l o) ∧
      ((IntrinsicSum Q p e l ∧ IntrinsicSum Q y e n) ∨
       (IntrinsicSum Q e l p ∧ IntrinsicSum Q e n y)) := by
    rcases adj with ye|en
    · obtain ⟨l,pe⟩ := group.reversible.toProbeSum.total p e
      exact ⟨l,rc_succ hp.1 pe,roc_live w hp.1 pe,.inl ⟨pe,ye⟩⟩
    obtain ⟨l,hl,le⟩ := (rc_cases hp.1).resolve_left hp.2.1
    have el := an_swap w le
    exact ⟨l,hl,fun lo => hp.2.2.1 (am_rev ((rc_add_zero w lo).mp el)),.inr ⟨el,en⟩⟩
  obtain ⟨l,hl,nl,side⟩ := pair
  have near : IntrinsicSum Q p e l ∨ IntrinsicSum Q e l p :=
    side.elim (fun h => .inl h.1) (fun h => .inr h.1)
  have hd := rc_succ (count_one w) two
  obtain ⟨v,hv,dl⟩ := cd_mul w hd hl
  obtain ⟨g,_,pg,vg⟩ := abc_smooth_odd_step w hp.1 two odd hi ii tj pj hl near dl
  have gl : IntrinsicSum Q g l n := by
    rcases side with ⟨pe,ye⟩|⟨el,en⟩
    · exact az_rotate w (an_swap w pg) pe ye
    obtain ⟨a,ga⟩ := group.reversible.toProbeSum.total g l
    have ea := az_rotate w el (an_swap w ga) pg
    exact (ag_rows w am_refl am_refl (group.cancel ea en am_refl)).mp ga
  have ln : SameRow Q l n := by
    refine (hs_row_cases w l n).resolve_right ?_
    intro ne
    have lv : CountDvd Q e o l v := ⟨d,hd,aq_comm w dl (cd_axis w hl)⟩
    have div := cd_add w (cd_trans w lv vg) (cd_self w hl) gl
    have vn := abc_smooth_twice w two support hl div ne dl
    have vl := cd_diff w hv hl vg vn gl
    have less : Smaller Q e o l v := ⟨l,hl,nl,(ri_double w two).mp dl⟩
    exact read_no_back w less (divisor_within w hv nl vl)
  rcases side with ⟨pe,ye⟩|⟨el,en⟩
  · exact rc_injective w pe ye ln
  exact group.single ((ag_rows w am_refl ln am_refl).mp el) en

#print axioms abc_smooth_odd_equal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
