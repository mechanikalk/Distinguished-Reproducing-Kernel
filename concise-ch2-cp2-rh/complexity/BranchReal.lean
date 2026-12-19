import BranchTranspose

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

/-- Opposite rows are fixed together under the adjoint. -/
theorem branch_real_neg (w : rw_marked Q e o f M D P)
    (ha : am_star Q e o a a) (ab : IntrinsicSum Q a b o) : am_star Q e o b b := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  have na := (an_left w en).mpr ab
  exact ac_star_product w (an_self w en) ha na na

/-- All square roots are fixed if any is. -/
theorem branch_real_square (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a x) : am_star Q e o a a ↔ ro_real_square Q e o x := by
  refine ⟨fun ha => ⟨a,ha,aa⟩,?_⟩
  rintro ⟨b,hb,bb⟩
  rcases rr_square_split w bb aa with eq|neg
  · exact am_star_move w hb eq eq
  exact branch_real_neg w hb neg

/-- Choose the root which is itself a square of a fixed row. -/
theorem branch_real_root (w : rw_marked Q e o f M D P) (hx : ro_real_square Q e o x) :
    ∃ a, ro_real_square Q e o a ∧ am_mul Q e o a a x := by
  obtain ⟨b,star,bb⟩ := hx
  rcases rr_sign w star with pos|⟨a,ha,ba⟩
  · exact ⟨b,pos,bb⟩
  obtain ⟨n,en,ne⟩ := (an_group w).inverse e
  have nn := (an_left w en).mpr ne
  exact ⟨a,ha,rr_square_product w nn bb ((an_left w en).mpr ba) am_one_left⟩

/-- Every positive power of a fixed row is fixed, as is the unit. -/
theorem branch_real_power (w : rw_marked Q e o f M D P)
    (ha : am_star Q e o a a) (ax : rpow_at Q e o a d x) : am_star Q e o x x := by
  refine rpow_induct ax (fun _ u => am_star Q e o u u) ?_ ?_
  · exact fun _ _ _ h => am_star_move w am_star_one (am_rev h) (am_rev h)
  exact fun _ _ _ _ _ ih _ mul => ac_star_product w ha ih mul mul

/-- At each doubling the root chosen above is available again. -/
theorem branch_real_depth (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (power : rpow_at Q e o t n d) :
    ∀ x, ro_real_square Q e o x → ∃ a, ro_real_square Q e o a ∧ rpow_at Q e o a d x := by
  refine rpow_induct power (fun _ m => ∀ x, ro_real_square Q e o x →
    ∃ a, ro_real_square Q e o a ∧ rpow_at Q e o a m x) ?_ ?_
  · intro _ m _ me x hx
    exact ⟨x,hx,rpow_move w (rpow_one w (am_star_axis w (ro_self w hx)))
      am_refl (am_rev me) am_refl⟩
  intro _ _ _ _ _ ih _ prod x hx
  obtain ⟨b,hb,bb⟩ := branch_real_root w hx
  obtain ⟨a,ha,ab⟩ := ih b hb
  have dd := ad_right w (an_group w) two am_one_left am_one_left prod
  exact ⟨a,ha,rpow_add w ab ab dd bb⟩

/-- On the fixed rows the common diagonal is the ordinary square.
    Therefore two such terminal rows above one input agree up to sign. -/
theorem branch_real_pair (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (power : rpow_at Q e o t n d)
    (ax : rpow_at Q e o a d x) (bx : rpow_at Q e o b d x)
    (ha : am_star Q e o a a) (hb : am_star Q e o b b) :
    SameRow Q a b ∨ IntrinsicSum Q a b o := by
  have square {c z : X} (hc : am_star Q e o c c) (cc : am_mul Q e o c c z) :
      ap_value Q e o c c z := by
    have ac := ad_axis w cc
    exact aq_norm w (ap_scalar w am_unit) (am_one_right w ac) hc cc
      (am_one_right w (am_closed w cc ac))
  have ra := am_star_axis w ha
  have rb := am_star_axis w hb
  obtain ⟨u,aa,_⟩ := am_total w ra a
  obtain ⟨v,bb,_⟩ := am_total w rb b
  obtain ⟨z,hz,_⟩ := ap_total w x x
  have uv := (branch_diagonal w two power a b x x u v z z ra rb ax bx
    (square ha aa) (square hb bb) hz hz).mpr am_refl
  exact rr_square_split w (am_move w aa am_refl am_refl uv) bb

#print axioms branch_real_neg
#print axioms branch_real_square
#print axioms branch_real_root
#print axioms branch_real_power
#print axioms branch_real_depth
#print axioms branch_real_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
