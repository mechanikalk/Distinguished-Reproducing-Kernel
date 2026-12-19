import BranchMatch

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

/-- The two halves of SameViews act together. Matching the unit row
    fixes the action on every input, before testing a particular entry. -/
theorem branch_scale (w : rw_marked Q e o f M D P) (r : SameViews Q R) :
    ∃ a, (∀ t, R e t ↔ Q a t) ∧
      ∀ x y, (∀ i, R x i ↔ Q y i) ↔ am_mul Q e o a x y := by
  obtain ⟨a,ea⟩ := views_row (views_reverse r) e
  have pair := repeat_paired.mp (views_paired w.1 r)
  refine ⟨a,ea,?_⟩
  intro x y
  constructor
  · exact fun xy => am_of pair ea xy
  intro ay
  obtain ⟨z,xz,only,_⟩ := branch_row r x
  exact (only y).mpr (am_congr w (am_of pair ea xz) ay am_refl am_refl)

/-- A positive entry measures the inverse scale. Consequently every
    entry with the same reading is present and every other one absent. -/
theorem branch_level (w : rw_marked Q e o f M D P) (ee : Q e e)
    (r : SameViews Q R) (hit : R x t) :
    ∃ a b, ap_value Q e o x t b ∧ am_mul Q e o a b e ∧ ¬ SameRow Q b o ∧
      (∀ u v, R u v ↔ ap_value Q e o u v b) ∧
      (∀ u v, (∀ i, R u i ↔ Q v i) ↔ am_mul Q e o a u v) ∧
      (∀ c, am_mul Q e o c b e → SameRow Q a c) ∧
      (∀ u, ∃ v, am_mul Q e o a u v ∧ ∀ S, SameViews Q S →
         ∀ i, ReadThrough Q R S u i ↔ S v i) := by
  obtain ⟨a,_,scale⟩ := branch_scale w r
  have contact {u v : X} : R u v → ∀ d, ap_value Q e o u v d → am_mul Q e o a d e := by
    intro uv d h
    obtain ⟨z,uz⟩ := views_row (views_reverse r) u
    have au := (scale u z).mp uz
    obtain ⟨j,ad,_⟩ := am_total w (ad_axis w au) d
    have ze := (branch_entry w ee z v).mp ((uz v).mp uv)
    exact am_move w ad am_refl am_refl (ap_unique w (ap_linear w h au ad) ze)
  obtain ⟨b,xt,_⟩ := ap_total w x t
  have ab := contact hit b xt
  have live : ¬ SameRow Q a o := fun h => am_one_live w ((am_zero w ab).mpr (.inl h))
  have nz : ¬ SameRow Q b o := fun h => am_one_live w ((am_zero w ab).mpr (.inr h))
  refine ⟨a,b,xt,ab,nz,?_,scale,?_,?_⟩
  · intro u v
    constructor
    · intro uv
      obtain ⟨d,h,_⟩ := ap_total w u v
      have db := (am_cancel w live (contact uv d h) ab).mpr am_refl
      exact ap_compat w h am_refl am_refl db
    intro h
    obtain ⟨z,uz⟩ := views_row (views_reverse r) u
    exact (uz v).mpr ((branch_entry w ee _ _).mpr (ap_linear w h ((scale u z).mp uz) ab))
  · intro c cb
    exact (am_cancel w nz (aq_comm w ab xt.1) (aq_comm w cb xt.1)).mpr am_refl
  intro u
  obtain ⟨v,av,_⟩ := am_total w (ad_axis w ab) u
  exact ⟨v,av,fun _ s _ => views_through s ((scale u v).mpr av)⟩

/-- The original positive entry supplies a positive entry of every
    table with the same views. A single shared contact forces equality
    of both whole tables. -/
theorem branch_identify (w : rw_marked Q e o f M D P) (ee : Q e e)
    (r : SameViews Q R) :
    (∃ t, R e t) ∧ ∀ x t, R x t → ∀ S, SameViews Q S →
      (S x t ↔ ∀ u v, R u v ↔ S u v) := by
  obtain ⟨i,ei⟩ := views_row (views_transpose r) e
  refine ⟨⟨i,(ei e).mp ee⟩,?_⟩
  intro x t hit S s
  refine ⟨?_,fun same => (same x t).mp hit⟩
  intro other
  obtain ⟨_,_,first,_,_,h,_⟩ := branch_level w ee r hit
  obtain ⟨_,_,second,_,_,k,_⟩ := branch_level w ee s other
  have same := ap_unique w first second
  exact fun u v => (h u v).trans (Iff.trans
    ⟨fun p => ap_compat w p am_refl am_refl same,
     fun p => ap_compat w p am_refl am_refl (am_rev same)⟩ (k u v).symm)

#print axioms branch_scale
#print axioms branch_level
#print axioms branch_identify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
