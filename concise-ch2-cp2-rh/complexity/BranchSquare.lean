import BranchScale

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

variable {i j : X}

/-- The same T appears twice in the local return. Evaluate the whole
    expression at an arbitrary row before imposing the local equation. -/
theorem branch_twice (w : rw_marked Q e o f M D P)
    (r : SameViews Q T) (ea : ∀ t, T e t ↔ Q a t)
    (aa : am_mul Q e o a a x) (s : SameViews Q S) (xi : am_mul Q e o x i j) (t : X) :
    ReadThrough Q T (ReadThrough Q S T) i t ↔ S j t := by
  obtain ⟨u,iu⟩ := views_row (views_reverse r) i
  obtain ⟨v,uv⟩ := views_row (views_reverse s) u
  obtain ⟨z,vz⟩ := views_row (views_reverse r) v
  obtain ⟨b,_,scale⟩ := branch_scale w s
  have pair := repeat_paired.mp (views_paired w.1 r)
  have ai : am_mul Q e o a i u := am_of pair ea iu
  have av : am_mul Q e o a v z := am_of pair ea vz
  obtain ⟨k,au,_⟩ := am_total w (ad_axis w aa) u
  have kj := am_congr w (am_compose w aa ai au) xi am_refl am_refl
  have bj := raq_cross w (am_move w au am_refl am_refl kj) ((scale u v).mp uv) av
  exact (views_through (views_product w.1 s r) iu).trans
    ((views_through r uv).trans ((vz t).trans (((scale j z).mpr bj) t).symm))

/-- Only the original local comparisons are tested. The square of
    the action follows from those tests. Conversely the square suffices
    for all the intervening tables at once. -/
theorem branch_square (w : rw_marked Q e o f M D P) (axis : Contact.A Q e x)
    (r : SameViews Q T) (ea : ∀ t, T e t ↔ Q a t) :
    (∀ S, SameViews Q S → ∀ t, Contact.A Q e t →
      (S x t ↔ ReadThrough Q T (ReadThrough Q S T) e t)) ↔ am_mul Q e o a a x := by
  have ax := frame_direction.mp axis
  have ae : am_mul Q e o a e a := am_of (repeat_paired.mp (views_paired w.1 r)) ea ea
  constructor
  · intro ret
    obtain ⟨j,aa,_⟩ := am_total w (ad_axis w ae) a
    have aj := am_closed w aa (ad_axis w ae)
    have cmp : Contact.Agree Q e x j := fun t h =>
      (ret Q (views_self Q) t h).trans
        (branch_twice w r ea aa (views_self Q) (am_one_right w aj) t)
    have xj := ap_sep w ax aj ((frame_directional w.1).mp cmp)
    exact am_move w aa am_refl am_refl (am_rev xj)
  exact fun aa _ s t _ => (branch_twice w r ea aa s (am_one_right w ax) t).symm

/-- Both signs of a nonzero action occur. There is no fixed nonzero
    row for this change of sign. -/
theorem branch_other (w : rw_marked Q e o f M D P) (aa : am_mul Q e o a a x)
    (live : ¬ SameRow Q x o) :
    ∃ b V, IntrinsicSum Q a b o ∧ ¬ SameRow Q a b ∧ am_mul Q e o b b x ∧
      SameViews Q V ∧ ∀ t, V e t ↔ Q b t := by
  obtain ⟨n,en,ne⟩ := (an_group w).inverse e
  obtain ⟨b,ab,_⟩ := (an_group w).inverse a
  have nn := (an_left w en).mpr ne
  have na := (an_left w en).mpr ab
  have bb := rr_square_product w nn aa na am_one_left
  have nb : ¬ SameRow Q b o := fun h => live ((am_zero w bb).mpr (.inl h))
  have diff : ¬ SameRow Q a b := fun h =>
    live ((am_zero w aa).mpr (.inl ((an_fixed w ab).mp h)))
  obtain ⟨H,J,pair,eb⟩ := (ra_axis w (ad_axis w bb)).resolve_left nb
  obtain ⟨V,views,map,_⟩ := views_table w.1 (repeat_paired.mpr pair)
  exact ⟨b,V,ab,diff,bb,views,map e b eb⟩

#print axioms branch_twice
#print axioms branch_square
#print axioms branch_other
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
