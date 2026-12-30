import OPMixedCube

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

/-- The product of n marked rows through r is at most the n-th power
    of r, independently of their order of removal. -/
theorem op_delete_bound (w : rw_marked Q e o f M D P) (hr : rc_count Q e o r)
    (prod : OPRowProduct Q e o S n u) (small : ∀ a, S a → Within Q e o a r)
    (rn : rpow_at Q e o r n v) : Within Q e o u v := by
  refine op_row_induct prod (fun U i x => (∀ a, U a → Within Q e o a r) →
    ∀ y, rpow_at Q e o r i y → Within Q e o x y) ?_ ?_ small v rn
  · intro U i x _ io xe _ y ri
    have ye := (rpow_zero_iff w (cd_axis w hr) io).mp ri
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans xe (am_rev ye))⟩
  intro U V a i j x z hit _ drop rest ih ij ax sub y rj
  obtain ⟨hi,hx⟩ := op_row_counts w rest
  obtain ⟨b,_,ri,_⟩ := rpow_total w (cd_axis w hr) hi
  obtain ⟨l,_,rx⟩ := cd_mul w hr hx
  have xb := ih (fun t vt => sub t ((drop t).mp vt).1) b ri
  have zl := op_within_mul w hx (sub a hit) (aq_comm w ax (cd_axis w hx))
    (aq_comm w rx (cd_axis w hx))
  exact within_trans w zl (op_within_mul w hr xb rx ((rpow_step w ri ij).mp rj))

theorem op_delete_live (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o S n u) (live : ∀ a, S a → ¬ SameRow Q a o) :
    ¬ SameRow Q u o := by
  refine prod (fun U _ x => (∀ a, U a → ¬ SameRow Q a o) → ¬ SameRow Q x o) ?_ ?_ live
  · exact fun _ _ _ _ _ xe _ xo => am_one_live w (am_trans (am_rev xe) xo)
  intro U V a i j x z hit _ drop ih _ ax sub
  exact aq_live w ax (sub a hit) (ih (fun t vt => sub t ((drop t).mp vt).1))

/-- A marked representative agrees with a removed row or survives
    into the remaining product. In either case it divides the product. -/
theorem op_delete_divides (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o S n u) : ∀ a, S a → CountDvd Q e o a u := by
  refine op_row_induct prod (fun U _ x => ∀ a, U a → CountDvd Q e o a x) ?_ ?_
  · exact fun _ _ _ empty _ _ a hit => (empty a hit).elim
  intro U V b i j x z _ hb drop rest ih _ bx a hit
  have hx := (op_row_counts w rest).2
  rcases hs_row_cases w a b with ab|diff
  · exact ⟨x,hx,am_move w bx (am_rev ab) am_refl am_refl⟩
  exact cd_trans w (ih a ((drop a).mpr ⟨hit,diff⟩)) ⟨b,hb,aq_comm w bx (cd_axis w hx)⟩

theorem op_delete_miss (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o S n u) (_live : ∀ a, S a → ¬ SameRow Q a o)
    (miss : ¬ CountDvd Q e o p u) : ∀ a, S a → ¬ CountDvd Q e o p a :=
  fun a hit pa => miss (cd_trans w pa (op_delete_divides w prod a hit))

#print axioms op_delete_bound
#print axioms op_delete_live
#print axioms op_delete_divides
#print axioms op_delete_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
