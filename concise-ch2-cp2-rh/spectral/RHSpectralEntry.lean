import RHPointLawClosure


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

/-- A Gram entry in the manuscript convention. The compact sign keeps
    the homogeneous pairing. The interior sign negates the entire pairing,
    so the scalar coordinate contributes the single negative direction. -/
def GramEntry (Q : X → X → Prop) (e o : X) (sign : Bool) (A B : X × X) (z : X) :=
  ∃ t, hs_form Q e o sign A B t ∧ hs_sign Q o sign t z

/-- One row times the input column. The input coefficient multiplies the
    entry with the probing vector in the first slot. -/
def GramRead (Q : X → X → Prop) (e o : X) (sign : Bool) {ι : Type}
    (H : (ι → X → Prop) → X → Prop) (Y : ι → X × X) (u : ι → X) (B : X × X) (t : X) :=
  H (fun j z => ∃ r, GramEntry Q e o sign B (Y j) r ∧ am_mul Q e o (u j) r z) t

/-- Eigenvalue and nonzero vector. Each row has to give the corresponding
    entry of the scalar multiple. No eigenbasis or reality is required. -/
def GramEigen (Q : X → X → Prop) (e o : X) (sign : Bool) {ι : Type}
    (I : ι → Prop) (H : (ι → X → Prop) → X → Prop) (Y : ι → X × X) (c : X) (u : ι → X) :=
  (∀ i, I i → Aligned Q e (u i)) ∧ (¬ ∀ i, I i → SameRow Q (u i) o) ∧
  ∀ i, I i → ∃ t, GramRead Q e o sign H Y u (Y i) t ∧ am_mul Q e o c (u i) t

theorem spectral_entry (w : rw_marked Q e o f M D P) (sign : Bool)
    (ra : Aligned Q e A.1) (rb : Aligned Q e B.1) :
    ∃ t, GramEntry Q e o sign A B t := by
  obtain ⟨r,h⟩ := hs_total w sign ra rb A.2 B.2
  obtain ⟨t,rt⟩ := hs_sign_total w sign r
  exact ⟨t,r,h,rt⟩

theorem spectral_axis (w : rw_marked Q e o f M D P)
    (a : GramEntry Q e o sign A B x) : Aligned Q e x := by
  obtain ⟨_,h,r⟩ := a
  exact hs_sign_axis w (hs_axis w h) r

theorem spectral_unique (w : rw_marked Q e o f M D P)
    (x₁ : GramEntry Q e o sign A B x) (x₂ : GramEntry Q e o sign A B y) :
    SameRow Q x y := by
  obtain ⟨_,h,r⟩ := x₁
  obtain ⟨_,g,s⟩ := x₂
  exact hs_sign_unique w r s (hs_unique w h g)

theorem spectral_adjoint (w : rw_marked Q e o f M D P)
    (ab : GramEntry Q e o sign A B x) (ba : GramEntry Q e o sign B A y) :
    am_star Q e o x y := by
  obtain ⟨_,h,r⟩ := ab
  obtain ⟨_,g,s⟩ := ba
  exact hs_sign_star w (hs_adjoint w h g) r s

theorem spectral_zero (w : rw_marked Q e o f M D P)
    (ab : GramEntry Q e o sign A B x) (z : SameRow Q x o) :
    hs_form Q e o sign A B o := by
  obtain ⟨_,h,r⟩ := ab
  exact (hs_zero w h).mp ((hs_sign_zero w r).mp z)

theorem spectral_scale (w : rw_marked Q e o f M D P)
    (ab : GramEntry Q e o sign A B x) (lm : am_star Q e o l m)
    (lb : am_mul Q e o l B.1 C.1) (ly : am_mul Q e o l B.2 C.2)
    (mx : am_mul Q e o m x y) : GramEntry Q e o sign A C y := by
  obtain ⟨r,h,s⟩ := ab
  obtain ⟨z,mr,_⟩ := am_total w (ad_axis w mx) r
  exact ⟨z,hs_second w h lm lb ly mr,hs_sign_scale w s mr mx⟩

theorem spectral_add (w : rw_marked Q e o f M D P)
    (ab : GramEntry Q e o sign A B x) (ac : GramEntry Q e o sign A C y)
    (bc : IntrinsicSum Q B.1 C.1 U.1) (uv : IntrinsicSum Q B.2 C.2 U.2)
    (xy : IntrinsicSum Q x y z) : GramEntry Q e o sign A U z := by
  obtain ⟨_,h,s⟩ := ab
  obtain ⟨_,g,t⟩ := ac
  obtain ⟨r,sum,sgn⟩ := hp_sign_sum w (hs_reverse_sign w s) (hs_reverse_sign w t) xy
  exact ⟨r,hs_add_right (U:=B) (V:=C) (W:=U) w h g bc uv sum,sgn⟩

#print axioms GramEntry
#print axioms GramRead
#print axioms GramEigen
#print axioms spectral_entry
#print axioms spectral_axis
#print axioms spectral_unique
#print axioms spectral_adjoint
#print axioms spectral_zero
#print axioms spectral_scale
#print axioms spectral_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
