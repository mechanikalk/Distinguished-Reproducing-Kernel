import SignedCofactor
import SignedRigidity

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
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- The action of the three columns on homogeneous representatives. -/
def hp_action (Q : X → X → Prop) (e o f : X) (F G H : X × X × X) (L M : X × X) :=
  ∃ i j k l, hp_coords Q e o f (L.1,i,j) L.2 ∧ hp_coords Q e o f (M.1,k,l) M.2 ∧
    hp_mulVec Q e o F G H (L.1,i,j) (M.1,k,l)

theorem hp_act (ax : hp_coords Q e o f A x) (uu : hp_coords Q e o f U u)
    (au : hp_mulVec Q e o F G H A U) : hp_action Q e o f F G H (A.1,x) (U.1,u) :=
  ⟨A.2.1,A.2.2,U.2.1,U.2.2,ax,uu,au⟩

theorem hp_action_total (w : rw_marked Q e o f M D P)
    (hf : hp_axes Q e F) (hg : hp_axes Q e G) (hh : hp_axes Q e H) :
    hs_defined Q e (hp_action Q e o f F G H) := by
  intro L rl
  obtain ⟨_,_,ax⟩ := hp_resolve w rl L.2
  obtain ⟨U,au⟩ := hp_vec_total w ax.1 F G H
  obtain ⟨u,uu⟩ := hp_coords_total w (hp_vec_axes w hf hg hh au)
  exact ⟨(U.1,u),hp_act ax uu au⟩

/-- Compare the two candidates for the transported pole on each point
    of the image. The determinant occurs without adjoint in the reading. -/
theorem hp_transport_read (w : rw_marked Q e o f M D P)
    (det : hp_det Q e o F G H d)
    (law : hs_preserves Q e o sign (hp_action Q e o f F G H))
    (left : hp_polar Q e o f sign A x B y T p) (right : hp_polar Q e o f sign U u V v W q)
    (au : hp_mulVec Q e o F G H A U) (bv : hp_mulVec Q e o F G H B V)
    (tz : hp_mulVec Q e o F G H T Z) (zs : hp_coords Q e o f Z s)
    (dm : am_star Q e o d m) (mi : am_mul Q e o m Z.1 a) (ms : am_mul Q e o m s b)
    {L N : X × X} (ln : hp_action Q e o f F G H L N) :
    ∃ r, hs_form Q e o sign N (W.1,q) r ∧ hs_form Q e o sign N (a,b) r := by
  obtain ⟨ax,by',tp,C,ab,ct⟩ := left
  obtain ⟨_,_,wq,E,uv,ew⟩ := right
  obtain ⟨_,_,_,_,yl,jn,yj⟩ := ln
  obtain ⟨i,yc⟩ := hp_dot_total w yl.1 C
  obtain ⟨r,di,_⟩ := am_total w (hp_det_axis w det) i
  have je := hp_volume_dot w det by'.1 yl.1 au bv yj ab uv yc di
  have nz := (law (hp_act yl jn yj) (hp_act tp zs tz) i).mp (hp_evaluate w yl tp ct yc)
  exact ⟨r,hp_evaluate w jn wq ew je,hs_second w nz (am_star_rev w dm) mi ms di⟩

/-- Signed isometries carry poles by the adjoint determinant times the
    image of the old pole. Every test row is reached by the frame theorem. -/
theorem hp_unitary_covariance (w : rw_marked Q e o f M D P)
    (det : hp_det Q e o F G H d)
    (law : hs_preserves Q e o sign (hp_action Q e o f F G H))
    (left : hp_polar Q e o f sign A x B y T p) (right : hp_polar Q e o f sign U u V v W q)
    (au : hp_mulVec Q e o F G H A U) (bv : hp_mulVec Q e o F G H B V)
    (tz : hp_mulVec Q e o F G H T Z) (zs : hp_coords Q e o f Z s)
    (dm : am_star Q e o d m) : hp_smul Q e o m Z W ∧ am_mul Q e o m s q := by
  have all := hp_action_total w det.1 det.2.1 det.2.2.1
  have cover := (hs_preserving_rigid w law all).1
  have rm := am_star_axis w (am_star_rev w dm)
  obtain ⟨I,mi⟩ := hp_smul_total w rm Z
  obtain ⟨b,ms,_⟩ := am_total w rm s
  have ib := hp_coords_scale w zs mi ms
  have eq := hp_separate w (sign := sign) ib right.2.2.1 (by
    intro Y z i j yz yi yw
    obtain ⟨L,_,N,ln,na,nx⟩ := cover (Y.1,z) yz.1.1
    obtain ⟨_,nw,ni⟩ := hp_transport_read w det law left right au bv tz zs dm mi.1 ms ln
    exact am_trans (hs_unique w yi (hs_move w ni na nx am_refl am_refl))
      (hs_unique w (hs_move w nw na nx am_refl am_refl) yw))
  exact ⟨⟨am_move w mi.1 am_refl am_refl eq.1.1,
    am_move w mi.2.1 am_refl am_refl eq.1.2.1,am_move w mi.2.2 am_refl am_refl eq.1.2.2⟩,
    am_move w ms am_refl am_refl eq.2⟩

#print axioms hp_action
#print axioms hp_act
#print axioms hp_action_total
#print axioms hp_transport_read
#print axioms hp_unitary_covariance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
