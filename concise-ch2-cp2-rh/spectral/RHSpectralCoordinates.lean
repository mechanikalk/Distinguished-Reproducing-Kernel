import RHSpectralNamed


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C U V W : X × X} {R S T Z : X × X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X} {N : ι → ι → X} {u₁ u₂ u₃ u₄ : ι → X}

/-- The three readings really are independent. Every scalar triple is
    attained in both signatures and determines its homogeneous argument
    up to equality of rows. -/
theorem spectral_coordinates (w : rw_marked Q e o f M D P) (sign : Bool) :
    ∀ i j k, Aligned Q e i → Aligned Q e j → Aligned Q e k →
    ∃ A : X × X, Aligned Q e A.1 ∧ GramEntry Q e o sign (e,o) A i ∧
      GramEntry Q e o sign (o,e) A j ∧ GramEntry Q e o sign (o,f) A k ∧
      ∀ B, GramEntry Q e o sign (e,o) B i → GramEntry Q e o sign (o,e) B j →
        GramEntry Q e o sign (o,f) B k → SameRow Q A.1 B.1 ∧ SameRow Q A.2 B.2 := by
  intro i j k ri rj rk
  obtain ⟨x,ix⟩ := hs_sign_total w sign i
  obtain ⟨y,jy⟩ := hs_sign_total w sign j
  obtain ⟨z,kz⟩ := hs_sign_total w sign k
  obtain ⟨A,ra,p,q,r⟩ := hs_basis_solve w sign
    (hs_sign_axis w ri ix) (hs_sign_axis w rj jy) (hs_sign_axis w rk kz)
  refine ⟨A,ra,⟨x,p,hs_reverse_sign w ix⟩,⟨y,q,hs_reverse_sign w jy⟩,
    ⟨z,r,hs_reverse_sign w kz⟩,?_⟩
  intro B bi bj bk
  have s := (spectral_signed (A:=(e,o)) (B:=B) (sign:=sign) w).mpr ⟨i,bi,ix⟩
  have t := (spectral_signed (A:=(o,e)) (B:=B) (sign:=sign) w).mpr ⟨j,bj,jy⟩
  have u := (spectral_signed (A:=(o,f)) (B:=B) (sign:=sign) w).mpr ⟨k,bk,kz⟩
  obtain ⟨_,_,xm,_⟩ := am_star_total w (hs_axis w p)
  obtain ⟨_,_,yn,_⟩ := am_star_total w (hs_axis w q)
  obtain ⟨_,_,zl,_⟩ := am_star_total w (hs_axis w r)
  exact hs_frame_compare (U:=A) (V:=B) w (hs_basis_frame w sign) (hs_swap w p xm)
    (hs_swap w s xm) (hs_swap w q yn) (hs_swap w t yn) (hs_swap w r zl) (hs_swap w u zl)

#print axioms spectral_coordinates
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
