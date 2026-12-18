import RHMovingLift
import RHContactProduct
import RHShellLimit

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- Tangency to the signed unit conic and unit oriented area velocity.
    V and W are the first coefficients of C and S in the parameter r/2.
    Here T is minus the signed S, so C V = T W. -/
def PolarTangent (Q : X → X → Prop) (e o c s t v u : X) :=
  ∃ a b d, am_mul Q e o c v a ∧ am_mul Q e o t u a ∧
    am_mul Q e o c u b ∧ am_mul Q e o s v d ∧ IntrinsicSum Q e d b

/-- D = 1 + sign * rho² and C² D = 1 force both conic equations.
    In particular C² = 1 + S T. -/
theorem polar_turn (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e x d) (xx : ap_value Q e o x x n)
    (rr : am_mul Q e o r r n) (cc : am_mul Q e o c c m)
    (md : am_mul Q e o m d e) (cr : am_mul Q e o c r s) :
    ∃ t a b j, Aligned Q e t ∧ hs_sign Q o sign s a ∧ IntrinsicSum Q a t o ∧
      am_mul Q e o s a b ∧ am_mul Q e o s t j ∧
      IntrinsicSum Q m b e ∧ IntrinsicSum Q e j m ∧ PolarTangent Q e o c s t t c := by
  obtain ⟨i,k,xi,ik,ek⟩ := (hs_affine w).mp base
  obtain ⟨a,sa⟩ := hs_sign_total w sign s
  obtain ⟨t,at',_⟩ := (an_group w).inverse a
  have rc := ad_axis w cc
  have rs := am_closed w cr (ad_axis w rr)
  have rt := az_diff_axis w (hs_sign_axis w rs sa) (am_null w) at'
  obtain ⟨u,mu,_⟩ := am_total w (ad_axis w md) n
  have ss := rr_square_product w cc rr cr mu
  obtain ⟨b,sb,_⟩ := am_total w rs a
  obtain ⟨j,sj,_⟩ := am_total w rs t
  obtain ⟨v,mk,_⟩ := am_total w (ad_axis w md) k
  have mi := am_move w mu am_refl (ap_unique w xx xi) am_refl
  have bv := hs_sign_unique w (hs_sign_scale w sa ss sb) (hs_sign_scale w ik mi mk) am_refl
  have mb := ag_distrib w ek (am_one_right w (ad_axis w md))
    (am_move w mk am_refl am_refl (am_rev bv)) md
  have bj := ag_distrib w at' sb sj (am_zero_right w rs)
  have ej := az_rotate w (an_swap w bj) (an_swap w mb)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) m).1
  obtain ⟨z,cz,_⟩ := am_total w rc t
  exact ⟨t,a,b,j,rt,sa,at',sb,sj,mb,an_swap w ej,z,m,j,cz,aq_comm w cz rt,cc,sj,an_swap w ej⟩

/-- The tangent system forces both first coefficients, including at S = 0. -/
theorem polar_tangent_unique (w : rw_marked Q e o f M D P)
    (nc : ¬ SameRow Q c o) (cc : am_mul Q e o c c m)
    (st : am_mul Q e o s t j) (ej : IntrinsicSum Q e j m)
    (jet : PolarTangent Q e o c s t v u) :
    SameRow Q u c ∧ SameRow Q v t := by
  obtain ⟨a,b,d,cv,tu,cu,sv,ed⟩ := jet
  have rc := ad_axis w cc
  obtain ⟨z,cb,_⟩ := am_total w rc b
  obtain ⟨l,cd,_⟩ := am_total w rc d
  have sa := raq_cross w cv sv cd
  have ju := am_compose w st tu sa
  have c1 := ag_distrib w ed (am_one_right w rc) cd cb
  have u1 := ad_right w (an_group w) ej am_one_left ju (am_compose w cc cu cb)
  have uc := (an_group w).cancel (an_swap w u1) (an_swap w c1) am_refl
  have tc := am_move w tu am_refl uc am_refl
  exact ⟨uc,(am_cancel w nc cv (aq_comm w tc rc)).mpr am_refl⟩

#print axioms PolarTangent
#print axioms polar_turn
#print axioms polar_tangent_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
