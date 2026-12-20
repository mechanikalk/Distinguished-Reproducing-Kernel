import OPImagePrescribe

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

/-- If every smaller residue is reproduced, the next possible
    change is bounded by the successor of the gap. Above the unit
    this is strictly below the new norm, even starting from zero. -/
theorem op_image_cost (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (xh : IntrinsicSum Q x h y) (he : IntrinsicSum Q h e a) (ye : ¬ SameRow Q y e)
    (yy : am_mul Q e o y y b) (be : IntrinsicSum Q b e n) (hq : rc_count Q e o q) :
    (∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Smaller Q e o d q →
      CongruentCount Q e o d x y) →
    Within Q e o q a ∧ Smaller Q e o q n ∧
      (CountDvd Q e o q n → (¬ SameRow Q q e) → ¬ CountCover Q e o n) := by
  intro same
  have ha := rc_succ hh he
  have qa := (op_bound w hq ha).resolve_right (fun aq =>
    read_no_back w (show Smaller Q e o h a from ⟨e,count_one w,am_one_live w,he⟩)
      (divisor_within w ha nh (residue_gap_dvd w ha hh xh (same a ha (roc_live w hh he) aq))))
  have hy := count_add w hx hh xh
  have ny : ¬ SameRow Q y o := fun yo => nh (ro_proper w (roc_nonnegative w hx)
    (roc_nonnegative w hh) ((ag_rows w am_refl am_refl yo).mp xh)).2
  obtain ⟨i,hi,ni,yi⟩ := cd_drop w hy hy (aq_live w yy ny ny) yy ye
  obtain ⟨k,xi⟩ := (an_group w).reversible.toProbeSum.total x i
  have hk := az_rotate w (an_swap w xh) xi yi
  have nk : ¬ SameRow Q k o := fun ko => ni (ro_proper w (roc_nonnegative w hx)
    (roc_nonnegative w hi) ((ag_rows w am_refl am_refl ko).mp xi)).2
  obtain ⟨l,hl,le⟩ := (rc_cases (count_add w hx hi xi)).resolve_left nk
  have ab : Within Q e o a b := ⟨l,hl,bezout_translate w (an_swap w le) he hk⟩
  have hb := count_mul w hy hy yy
  have hn := rc_succ hb be
  have qn := (op_bound w hn hq).resolve_left (fun nq =>
    read_no_back w (show Smaller Q e o b n from ⟨e,count_one w,am_one_live w,be⟩)
      (within_trans w nq (within_trans w qa ab)))
  refine ⟨qa,qn,?_⟩
  intro hit qe cover
  rcases cover.2.2 q hq ((count_image_order w hn).mp hit) with back|full
  · have eq := cd_antisymm w hit (back (cd_self w hq))
    exact read_no_back w qn ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩
  exact qe ((count_image_top w hq).mp full)

#print axioms op_image_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
