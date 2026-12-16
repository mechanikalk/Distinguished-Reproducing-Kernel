import SignedBallDirection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}


theorem hs_standard_marks (w : rw_marked Q e o f M D P)
    (c : hs_channel Q e o (rmv Q e o) L) :
    ConstantRow L j i ↔ SameRow Q j o ∧ SameRow Q e i := by
  rcases (hs_standard_direction w).mp c with ⟨_,k⟩|⟨_,l⟩
  · exact (hs_constant_cells w k (L := ac_partner Q e o) (fun _ _ _ => Iff.rfl)).1
  exact (hs_constant_cells w (K := ac_compact Q e o) (fun _ _ _ => Iff.rfl) l).2

theorem hs_standard_output (w : rw_marked Q e o f M D P)
    (c : hs_channel Q e o (rmv Q e o) L) (v : L x y z) :
    Aligned Q e z ∧ ∀ t, SameRow Q z t → L x y t := by
  rcases (hs_standard_direction w).mp c with ⟨_,k⟩|⟨_,l⟩
  · have h := (k x y z).mp v
    refine ⟨?_,fun t zt => (k x y t).mpr ((ac_move w am_refl am_refl zt).1 h)⟩
    obtain ⟨a,xy,s⟩ := h
    obtain ⟨_,g,axis⟩ := ac_shift_total w xy.1
    exact am_along axis (ac_shift_unique w g s am_refl)
  have h := (l x y z).mp v
  refine ⟨?_,fun t zt => (l x y t).mpr ((ac_move w am_refl am_refl zt).2 h)⟩
  obtain ⟨_,_,_,_,_,_,inv⟩ := h
  rcases hs_inverse_flip w inv with ⟨zo,_⟩|m
  · exact am_along (am_null w) (am_rev zo)
  exact ad_axis w m

/-- An entrywise reciprocal retains zero and the unit even in a
    presentation with multiple names for a single output. -/
theorem hs_reciprocal_marks (w : rw_marked Q e o f M D P)
    (c : hs_channel Q e o (rmv Q e o) L)
    (r : ∀ x y z, K x y z ↔ ∃ t, L x y t ∧ ac_recip Q e o t z) :
    ConstantRow K j i ↔ SameRow Q j o ∧ SameRow Q e i := by
  constructor
  · intro h
    obtain ⟨a,v,ai⟩ := (r j o i).mp (h o)
    have row : ConstantRow L j a := by
      intro x
      obtain ⟨b,t,bi⟩ := (r j x i).mp (h x)
      exact (hs_standard_output w c t).2 a
        (ac_recip_unique w (hs_inverse_flip w bi) (hs_inverse_flip w ai) am_refl)
    obtain ⟨jo,ea⟩ := (hs_standard_marks w c).mp row
    have ee : ac_recip Q e o e e := .inr am_one_left
    exact ⟨jo,ac_recip_unique w ee ai ea⟩
  rintro ⟨jo,ei⟩ x
  exact (r j x i).mpr ⟨e,(hs_standard_marks w c).mpr ⟨jo,am_refl⟩ x,
    .inr (am_move w am_one_left am_refl ei am_refl)⟩

theorem hs_reciprocal_back (w : rw_marked Q e o f M D P)
    (c : hs_channel Q e o (rmv Q e o) L)
    (r : ∀ x y z, K x y z ↔ ∃ t, L x y t ∧ ac_recip Q e o t z) :
    L x y z ↔ ∃ t, K x y t ∧ ac_recip Q e o t z := by
  constructor
  · intro v
    obtain ⟨t,zt⟩ := ac_recip_total w (hs_standard_output w c v).1
    exact ⟨t,(r x y t).mpr ⟨z,v,zt⟩,hs_inverse_flip w zt⟩
  rintro ⟨t,k,tz⟩
  obtain ⟨a,h,at'⟩ := (r x y t).mp k
  exact (hs_standard_output w c h).2 z
    (ac_recip_unique w (hs_inverse_flip w at') tz am_refl)

/-- Any constant row can provide the two names used in the ball test. -/
theorem hs_diagonal_names (w : rw_marked Q e o f M D P)
    (c : hs_channel Q e o (rmv Q e o) L) (ei : SameRow Q e i) (oj : SameRow Q o j)
    (hx : rball Q i j x) (nx : ¬ SameRow Q x j) (v : L x x t) :
    ¬ rball Q i j t ∧ ∀ u, ac_recip Q e o t u → rball Q i j u := by
  have g := rw_across (dc_rows w.1) ei oj am_refl w
  have cell := (hs_standard_cell w c v).imp (hs_rebase_compact w ei oj) (hs_rebase_partner w ei oj)
  obtain ⟨_,outside,inv⟩ := hs_diagonal_out g hx nx cell
  exact ⟨outside,fun u r => inv u (hs_rebase_recip w ei oj r)⟩

#print axioms hs_standard_marks
#print axioms hs_standard_output
#print axioms hs_reciprocal_marks
#print axioms hs_reciprocal_back
#print axioms hs_diagonal_names
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
