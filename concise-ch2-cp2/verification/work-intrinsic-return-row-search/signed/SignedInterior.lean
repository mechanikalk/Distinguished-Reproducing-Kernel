import SignedCycles

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Keep the scalar and adjoint information in the construction of the
    nonzero interior point. The inverse of the double unit is self-adjoint. -/
theorem hs_interior_half (w : rw_marked Q e o f M D P) :
    ∃ t, IntrinsicSum Q t t e ∧ am_star Q e o t t ∧ rball Q e o t ∧ ¬ SameRow Q t o := by
  obtain ⟨a,ra,ee,_⟩ := ah_sum w am_unit am_unit
  have ea : ro_less Q e o e a := ⟨e,ro_unit w,ee⟩
  have pa := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp (ro_unit w)) ea)
  obtain ⟨t,rt,nt,_,_,ta,_⟩ := am_inverse w ra pa.2
  have st := ro_quot w pa.1 (ro_unit w).1 pa.2 ta
  have te := (ro_dilate w ⟨st,nt⟩ (am_one_right w rt) ta).mp ea
  obtain ⟨b,tt,_⟩ := am_total w rt t
  have diag := aq_second w (ap_scalar w rt) (ro_self w st) (am_one_right w rt) tt
  have half := ag_distrib w ee (am_one_right w rt) (am_one_right w rt) ta
  exact ⟨t,half,ro_self w st,⟨b,diag,rball_factor w st (.inl te) te tt⟩,nt⟩

theorem hs_scalar_mirror (w : rw_marked Q e o f M D P) (h : am_star Q e o x y) :
    hs_mirror Q e o f (e,x) (e,y) := by
  have g := an_group w
  have coords {a : X} (ra : Aligned Q e a) : hp_coords Q e o f (e,a,o) a :=
    ⟨⟨am_unit,ra,am_null w⟩,o,am_zero_left,(g.reversible.toProbeSum.zero g.origin a).2⟩
  exact ⟨x,o,y,o,coords (am_star_axis w h),coords (am_star_axis w (am_star_rev w h)),
    am_star_one,h,am_star_zero⟩

theorem hs_affine_live (w : rw_marked Q e o f M D P) (sign : Bool)
    (h : rball Q e o x) : ¬ hs_pair Q e o sign e x e x o := by
  cases sign with
  | true => exact fun z' => am_one_live w ((hs_anisotropic w).mp z').1
  | false => exact fun z' => rball_avoid w h h ((hs_boundary w).mp z')

theorem hs_from_origin (w : rw_marked Q e o f M D P) (sign : Bool) (x : X) :
    hs_pair Q e o sign e o e x e := by
  have g := an_group w
  have oo : hs_sign Q o sign o o := by
    cases sign with
    | true => exact am_refl
    | false => exact (g.reversible.toProbeSum.zero g.origin o).1
  exact (hs_affine w).mpr ⟨o,o,ap_zero w x,oo,(g.reversible.toProbeSum.zero g.origin e).2⟩

/-- The unit shift and either sign preserve a distinction between the
    two orientations of an edge. -/
theorem hs_distinguish (w : rw_marked Q e o f M D P)
    (xy : ap_value Q e o x y a) (yx : ap_value Q e o y x b) (ne : ¬ SameRow Q a b)
    (h : hs_pair Q e o sign e x e y r) (g : hs_pair Q e o sign e y e x s) :
    ¬ SameRow Q r s := by
  obtain ⟨_,_,ab,ai,ei⟩ := (hs_affine w).mp h
  obtain ⟨_,_,ba,bj,ej⟩ := (hs_affine w).mp g
  intro rs
  have eq := hs_sign_unique w (hs_reverse_sign w ai) (hs_reverse_sign w bj)
    ((an_group w).cancel ei ej rs)
  exact ne (am_trans (ap_unique w xy ab) (am_trans eq (ap_unique w ba yx)))

/-- Multiplying a nonzero interior point by the quarter-turn gives two
    different oriented edge values. Both images have the old diagonal. -/
theorem hs_turn_pair (w : rw_marked Q e o f M D P)
    (hx : rball Q e o x) (nx : ¬ SameRow Q x o) (sx : am_star Q e o x x) :
    ∃ y z, am_star Q e o y z ∧ rball Q e o y ∧ rball Q e o z ∧
    (∃ a b, ap_value Q e o x y a ∧ ap_value Q e o y x b ∧ IntrinsicSum Q a b o ∧
      ¬ SameRow Q a b) ∧
    ∀ sign r s, hs_pair Q e o sign e x e y r → hs_pair Q e o sign e y e x s →
      ¬ SameRow Q r s := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,j,_,ie,_,_,ij,_,ne,star,opp,_,_,ji,_⟩ := an_quarter w en
  obtain ⟨y,iy,_⟩ := am_total w (ad_axis w ie) x
  obtain ⟨z,jz,_⟩ := am_total w (ad_axis w ji) x
  obtain ⟨a,xx,lt⟩ := hx
  obtain ⟨u,iu,_⟩ := am_total w (ad_axis w ie) a
  obtain ⟨v,jv,_⟩ := am_total w (ad_axis w ji) a
  have yx := ap_linear w xx iy iu
  have zx := ap_linear w xx jz jv
  have xy := aq_second w xx star iy jv
  have ju : am_mul Q e o e a a := am_one_left
  obtain ⟨b,jb,_⟩ := am_total w (ad_axis w ji) u
  obtain ⟨c,ic,_⟩ := am_total w (ad_axis w ij) v
  have ba := am_congr w (am_compose w ji iu jb) ju am_refl am_refl
  have ca := am_congr w (am_compose w ij jv ic) ju am_refl am_refl
  have yy := aq_second w yx star iy (am_move w jb am_refl am_refl ba)
  have zz := aq_second w zx (am_star_rev w star) jz (am_move w ic am_refl am_refl ca)
  have na : ¬ SameRow Q a o := fun z' => nx ((ah_anisotropic w xx).mp z')
  have vu : ¬ SameRow Q v u := fun h => ne (am_rev ((am_cancel w na
    (aq_comm w jv xx.1) (aq_comm w iu xx.1)).mpr h))
  exact ⟨y,z,ac_star_product w star sx iy jz,⟨a,yy,lt⟩,⟨a,zz,lt⟩,
    ⟨v,u,xy,yx,ad_right w (an_group w) (an_swap w opp) jv iu am_zero_left,vu⟩,
    fun _ _ _ => hs_distinguish w xy yx vu⟩

#print axioms hs_interior_half
#print axioms hs_scalar_mirror
#print axioms hs_affine_live
#print axioms hs_from_origin
#print axioms hs_distinguish
#print axioms hs_turn_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
