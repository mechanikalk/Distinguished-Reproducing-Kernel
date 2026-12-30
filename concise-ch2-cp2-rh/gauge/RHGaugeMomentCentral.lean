import RHGaugeMomentAffine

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
variable {K L : X → X → X → Prop} {sign : Bool}

variable {g h : X} {U V W Z : X × X}
variable {A B : (X × X) → (X × X) → Prop} {R : X → X → Prop}

/-- The central scalar j is ε times the adjoint of the turn i.
    Since the quarter turn is skew, this is exactly −ε i. -/
def GaugeMomentCenter (Q : X → X → Prop) (e o : X) (sign : Bool) (i j : X) :=
  ∃ k, am_star Q e o i k ∧ hs_sign Q o sign k j

theorem gauge_moment_center (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (sign : Bool) :
    ∃ j, GaugeMomentCenter Q e o sign i j ∧
      (∀ l, GaugeMomentCenter Q e o sign i l → l = j) ∧
      ∃ k, IntrinsicSum Q i k o ∧ hs_sign Q o sign k j := by
  obtain ⟨k,rk,ik,_⟩ := am_star_total w (turn_axis w hi)
  obtain ⟨j,kj⟩ := hs_sign_total w sign k
  refine ⟨j,⟨k,ik,kj⟩,?_,k,(turn_star w hi ik).1,kj⟩
  rintro l ⟨p,ip,pl⟩
  exact pin (rw_exact pin (hs_sign_axis w rk kj))
    (hs_sign_unique w pl kj (am_star_congr w ip ik am_refl))

theorem gauge_moment_center_skew (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (cen : GaugeMomentCenter Q e o sign i j) :
    Aligned Q e j ∧ GaugeMomentPlaneSkew Q e o (am_mul Q e o j) := by
  obtain ⟨k,ik,kj⟩ := cen
  obtain ⟨p,ip⟩ := hs_sign_total w sign i
  have ki := am_star_rev w ik
  exact ⟨hs_sign_axis w (am_star_axis w ki) kj,
    gauge_moment_scalar_skew w (hs_sign_star w ki kj ip)
      (gauge_moment_signed_zero w kj ip (an_swap w (turn_star w hi ik).1))⟩

/-- The sign on the pairing and the sign on the generator cancel.
    This applies even at a null diagonal, where the moment is undefined. -/
theorem gauge_moment_central (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (cen : GaugeMomentCenter Q e o sign i j)
    (diag : hs_pair Q e o sign e x e x d) (xx : ap_value Q e o x x n) :
    GaugeMoment Q e o sign i (GaugeMomentLift Q e o (am_mul Q e o j)) (e,x) m ↔
      ¬ SameRow Q d o ∧ am_mul Q e o m d n := by
  obtain ⟨rj,sk⟩ := gauge_moment_center_skew w hi cen
  obtain ⟨k,ik,kj⟩ := cen
  obtain ⟨y,jx,_⟩ := am_total w rj x
  obtain ⟨p,jn,_⟩ := am_total w rj n
  have rk := am_star_axis w (am_star_rev w ik)
  obtain ⟨a,kn,_⟩ := am_total w rk n
  have pa := hs_sign_scale w (hs_reverse_sign w kj) (aq_comm w jn xx.1) (aq_comm w kn xx.1)
  have ia := contact_path w (turn_star w hi ik).2 kn (am_one_left (x:=n))
  refine (gauge_moment_affine w sk jx diag (ap_linear w xx jx jn) pa).trans ⟨?_,?_⟩
  · rintro ⟨nd,b,ib,md⟩
    exact ⟨nd,am_move w md am_refl am_refl (am_congr w ib ia am_refl am_refl)⟩
  exact fun h => ⟨h.1,n,ia,h.2⟩

#print axioms GaugeMomentCenter
#print axioms gauge_moment_center
#print axioms gauge_moment_center_skew
#print axioms gauge_moment_central
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
