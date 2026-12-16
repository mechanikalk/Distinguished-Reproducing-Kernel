import SignedSingleColumn
import SignedProbe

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
variable {R S T : X → X → Prop}

/-- A point y paired to x at one has the minimum possible norm when
    its squared norm is inverse to that of x. Such a y always exists. -/
theorem hs_normal_probe (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (na : ¬ SameRow Q a o) :
    ∃ y b, ap_value Q e o x y e ∧ ap_value Q e o y y b ∧ am_mul Q e o a b e := by
  obtain ⟨b,rb,_,_,ab,ba,_⟩ := am_inverse w xx.1 na
  obtain ⟨y,bx,_⟩ := am_total w rb x
  have xy := aq_second w xx (ro_inv_fixed w (aq_star w xx xx) ab rb) bx ba
  exact ⟨y,b,xy,ap_linear w xy bx (am_one_right w rb),ab⟩

/-- At equality with pairing one, the first row is a prescribed
    multiple of the second. No comparison against an outside frame. -/
theorem hs_probe_multiple (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (yy : ap_value Q e o y y b)
    (ab : am_mul Q e o a b e) (xy : ap_value Q e o x y e)
    (ay : am_mul Q e o a y z) : SameRow Q x z := by
  have sa := aq_star w xx xx
  have ae := am_one_right w xx.1
  have xz := aq_second w xy sa ay ae
  have zy := ap_linear w yy ay ab
  exact hs_probe_identify w xx (ap_swap w xz sa) xz (aq_second w zy sa ay ae)

/-- Recover the opposite of an image by comparing two cells against
    the same column. One base is the double unit and the other is zero. -/
theorem hs_probe_opposite (w : rw_marked Q e o f M D P)
    (xn : IntrinsicSum Q x n o) (xy : ap_value Q e o x y e)
    (uu : ap_value Q e o u u a) (vv : ap_value Q e o v v a)
    (pp : ap_value Q e o p p b) (ab : am_mul Q e o a b e)
    (hit : ∃ r, ac_compact Q e o x y r ∧ ac_compact Q e o u p r)
    (other : ∃ s, ac_compact Q e o n y s ∧ ac_compact Q e o v p s) :
    IntrinsicSum Q u v o := by
  obtain ⟨_,⟨_,h,g⟩,c⟩ := hit
  have up := hs_unit_saturation w uu pp ab (hs_shift_move w g (ap_unique w h xy) am_refl) c
  obtain ⟨s,⟨i,ny,si⟩,j,vp,sj⟩ := other
  obtain ⟨k,ek,_⟩ := (an_group w).inverse e
  have ei := (ag_rows w am_refl (ap_unique w (hs_negate_pair w xn ek xy) ny) am_refl).mp ek
  have ej := (ac_shift_zero w sj).mp ((ac_shift_zero w si).mpr ei)
  obtain ⟨t,vt,_⟩ := (an_group w).inverse v
  have tp := hs_negate_pair w vt (an_swap w ej) vp
  obtain ⟨_,ap',_⟩ := am_total w uu.1 p
  have uz := hs_probe_multiple w uu pp ab up ap'
  have tz := hs_probe_multiple w (hs_two_negatives w vt vt vv) pp ab tp ap'
  exact (ag_rows w (am_trans uz (am_rev tz)) am_refl am_refl).mpr (an_swap w vt)

/-- Totality supplies the one auxiliary column. The relation need
    not be assumed onto, single-valued, or compatible with sums. -/
theorem hs_single_opposite (w : rw_marked Q e o f M D P)
    (face : (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∨
      (∀ x y z, K x y z ↔ ac_partner Q e o x y z))
    (all : ∀ x, ∃ u, R x u)
    (hits : ∀ {x y u v}, R x u → R y v → ∃ z, K x y z ∧ K u v z)
    (xn : IntrinsicSum Q x n o) (xu : R x u) (nv : R n v) : IntrinsicSum Q u v o := by
  obtain ⟨a,xx,_⟩ := ap_total w x x
  have uu := hs_single_diagonal w face (hits xu xu) xx
  have vv := hs_single_diagonal w face (hits nv nv) (hs_two_negatives w xn xn xx)
  rcases ro_cases w a with ao|na
  · have uo := (ah_anisotropic w uu).mp ao
    have vo := (ah_anisotropic w vv).mp ao
    exact (ag_rows w uo vo am_refl).mpr ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  obtain ⟨y,b,xy,yy,ab⟩ := hs_normal_probe w xx na
  obtain ⟨p,pp,read⟩ := hs_single_column w face all hits yy
  exact hs_probe_opposite w xn xy uu vv pp ab (read xu) (read nv)

#print axioms hs_normal_probe
#print axioms hs_probe_multiple
#print axioms hs_probe_opposite
#print axioms hs_single_opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
