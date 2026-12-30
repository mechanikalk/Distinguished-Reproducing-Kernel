import BSDReturn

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


variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {N : (X × (α → X)) × (X × (α → X))} {h : X}

/-- The same turn preserves and reflects agreement of the signed rows. -/
theorem bi_same (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (rh : Aligned Q e h) (ih : am_mul Q e o i h d)
    (rk : Aligned Q e k) (ik : am_mul Q e o i k a) :
    SameRow Q h k ↔ SameRow Q d a := by
  obtain ⟨j,_,ij,_⟩ := am_star_total w (turn_axis w hi)
  have ni : ¬ SameRow Q i o := fun io =>
    am_one_live w ((am_zero w (turn_star w hi ij).2).mpr (.inl io))
  exact ⟨fun hk => am_congr w (aq_comm w ih rh) (aq_comm w ik rk) hk am_refl,
    (am_cancel w ni ih ik).mpr⟩

/-- Both signs occur over a nonzero squared displacement. They are
    distinct, and every other lift agrees with one of them by rows. -/
theorem bi_signs (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (rh : Aligned Q e h) (ih : am_mul Q e o i h d)
    (dd : am_mul Q e o d d z) (nz : ¬ SameRow Q z o) :
    ∃ g b, Aligned Q e g ∧ am_mul Q e o i g b ∧ am_mul Q e o b b z ∧
      IntrinsicSum Q d b o ∧ ¬ SameRow Q h g ∧
      ∀ k a, Aligned Q e k → am_mul Q e o i k a → am_mul Q e o a a z →
        SameRow Q h k ∨ SameRow Q g k := by
  have grp := an_group w
  obtain ⟨g,hg⟩ := grp.reversible.onto h o
  have rg := az_diff_axis w rh (am_null w) hg
  obtain ⟨b,ib,_⟩ := am_total w (turn_axis w hi) g
  have db := ag_distrib w hg ih ib (am_zero_right w (turn_axis w hi))
  have rb := am_closed w ib rg
  obtain ⟨_,bd,_⟩ := am_total w rb d
  obtain ⟨_,bb,_⟩ := am_total w rb b
  have left := ad_right w grp (an_swap w db) bd dd am_zero_left
  have right := ag_distrib w db bd bb (am_zero_right w rb)
  refine ⟨g,b,rg,ib,am_move w bb am_refl am_refl (an_unique w right left),db,?_,?_⟩
  · intro same
    have eq := (bi_same w hi rh ih rg ib).mp same
    have twice := (ag_rows w am_refl (am_rev eq) am_refl).mp db
    have zero := ri_half_unique w twice (grp.reversible.toProbeSum.zero (ra_origin w) o).1 am_refl
    exact nz ((am_zero w dd).mpr (.inl zero))
  intro k a rk ik aa
  rcases rr_square_split w dd aa with da|da
  · exact .inl ((bi_same w hi rh ih rk ik).mpr da)
  exact .inr ((bi_same w hi rg ib rk ik).mpr (an_unique w db da))

#print axioms bi_same
#print axioms bi_signs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
