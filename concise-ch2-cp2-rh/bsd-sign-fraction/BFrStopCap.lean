import BFrBandCases

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}

/-- A finite check either gives a linear cap at all earlier endpoints
    or produces one live index exceeding it. When the cap holds
    through b, such an index also lies beyond b. -/
theorem bfr_stop_cases (w : rw_marked Q e o f M D P) (src : BOData Q e o R)
    (hb : rc_count Q e o b) (hk : rc_count Q e o k) (early : BFrCap Q e o R b k)
    (hn : rc_count Q e o n) :
    BFrCap Q e o R n k ∨ ∃ m x y, rc_count Q e o m ∧ ¬ SameRow Q m o ∧
      Within Q e o b m ∧ Within Q e o m n ∧ BOScan Q e o (BSmSize Q e o R) o m x ∧
      am_mul Q e o k m y ∧ Smaller Q e o y x := by
  rcases bfr_band_cases w src hb hk hn with cap|hit
  · refine .inl ?_
    intro m x y hm mn read km
    obtain ⟨a,ha,ba|ma⟩ := rc_distance w hb hm
    · exact cap m x y hm ⟨a,ha,ba⟩ mn read km
    exact early m x y hm ⟨a,ha,ma⟩ read km
  exact .inr hit

/-- A prefix through b is bounded by its last sum plus one.
    This one extra unit keeps the slope positive for a blank prefix. -/
theorem bfr_stop_early (w : rw_marked Q e o f M D P)
    (src : BOData Q e o R) (hb : rc_count Q e o b) :
    ∃ a, rc_count Q e o a ∧ ¬ SameRow Q a o ∧
      ∀ t, rc_count Q e o t → Within Q e o a t → BFrCap Q e o R b t := by
  have mag := bmag_size_data w src
  obtain ⟨x,read⟩ := bo_exists w mag (rc_null am_refl) hb
  have hx := (biv_seen w read (fun _ _ _ _ _ hit => hit.1)).1
  obtain ⟨a,xe⟩ := (an_group w).reversible.toProbeSum.total x e
  refine ⟨a,rc_succ hx xe,roc_live w hx xe,?_⟩
  intro t ht at' m y z hm mb first tm
  rcases hs_row_cases w m o with mo|nm
  · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_trans (bk_empty w mo first) (am_rev ((am_zero w tm).mpr (.inr mo))))⟩
  have yx := (bsz_flat_mono w mag (fun _ _ _ _ hit => hit.1) hm hb mb first read).2
  exact within_trans w yx (within_trans w (within_trans w ⟨e,count_one w,xe⟩ at')
    (be_mono w ht (be_pos w hm nm) (am_one_right w (cd_axis w ht)) tm))

#print axioms bfr_stop_cases
#print axioms bfr_stop_early
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
