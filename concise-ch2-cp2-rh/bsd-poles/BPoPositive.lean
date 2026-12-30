import BCnReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F G : X → X → Prop}
variable {e o f A B h n i k d a : X}

/-- Each step along a prime column adds the old reading at the new
    power to the preceding divisor sum. The unit starts a positive
    count, which stays positive if all the old readings are counts. -/
theorem bpo_positive_pass (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (unit : F e e) (prime : CountPrime Q e o n)
    (old : ∀ j m v, rpow_at Q e o n j m → F m v → rc_count Q e o v)
    (pow : rpow_at Q e o n k d) (da : BODiv Q e o F d a) :
    rc_count Q e o a ∧ ¬ SameRow Q a o := by
  have out := bo_repeat_data w data
  have start : BODiv Q e o F e e := bo_initial w (cd_self w (count_one w)) unit
  refine rpow_induct pow (fun _ l => ∀ x, BODiv Q e o F l x →
    rc_count Q e o x ∧ ¬ SameRow Q x o) ?_ ?_ a da
  · intro _ l _ le x lx
    have ex := out.2.2 e l e x (count_one w) (am_one_live w) (am_rev le) start lx
    exact ⟨count_move w (count_one w) ex,fun xo => am_one_live w (am_trans ex xo)⟩
  intro j s l m prev ih js nl x mx
  obtain ⟨hl,live⟩ := tally_input w ((multiplicity_power w prime prev n).1 am_refl)
  obtain ⟨u,lu⟩ := out.1 l hl live
  obtain ⟨v,mv⟩ := data.1 m (count_mul w prime.1 hl nl) (aq_live w nl prime.2.1 live)
  have uv := bv_power w data prime prev nl lu mv mx
  obtain ⟨hu,nu⟩ := ih u lu
  have hv := old s m v (rpow_succ prev js nl) mv
  exact ⟨count_add w hu hv uv,fun xo => nu (ro_proper w (roc_nonnegative w hu)
    (roc_nonnegative w hv) ((ag_rows w am_refl am_refl xo).mp uv)).1⟩

/-- The mask omits two. Its initial column is the unit followed by
    zeros, so every positive number of passes gives a live count at
    every power of two, including the zeroth power. -/
theorem bpo_positive (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ni : ¬ SameRow Q i o)
    (pow : rpow_at Q e o n k d) (da : G d a) : rc_count Q e o a ∧ ¬ SameRow Q a o := by
  have law := bu_reading w hA hB mask
  obtain ⟨_,two',_,div⟩ := ((bu_mask w hA hB).2 h mask).2.1
  have nh := cd_move w div ((an_group w).single two' two) am_refl
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have run : BOData Q e o G ∧ G e e ∧ ∀ j m v, rpow_at Q e o n j m → G m v →
      rc_count Q e o v ∧ (¬ SameRow Q i o → ¬ SameRow Q v o) := by
    refine path (fun s H => BOData Q e o H ∧ H e e ∧ ∀ j m v, rpow_at Q e o n j m →
      H m v → rc_count Q e o v ∧ (¬ SameRow Q s o → ¬ SameRow Q v o)) ?_ ?_
    · intro s so
      refine ⟨law.1,one,?_⟩
      intro j m v pm mv
      refine ⟨?_,fun live => (live so).elim⟩
      rcases hs_row_cases w j o with jo|nj
      · have me := (rpow_zero_iff w (cd_axis w prime.1) jo).mp pm
        exact count_move w (count_one w)
          (law.1.2.2 e m e v (count_one w) (am_one_live w) (am_rev me) one mv)
      have nm := (multiplicity_support w prime ((multiplicity_power w prime pm n).1 am_refl)).mpr nj
      exact rc_null ((law.2.1 n prime).2 nh m v nm mv)
    rintro _ _ H ⟨data,unit,old⟩ _
    refine ⟨bo_repeat_data w data,bo_initial w (cd_self w (count_one w)) unit,?_⟩
    intro j m v pm mv
    have live := bpo_positive_pass w data unit prime
      (fun l b u pb bu => (old l b u pb bu).1) pm mv
    exact ⟨live.1,fun _ => live.2⟩
  have result := run.2.2 k d a pow da
  exact ⟨result.1,result.2 ni⟩

#print axioms bpo_positive_pass
#print axioms bpo_positive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
