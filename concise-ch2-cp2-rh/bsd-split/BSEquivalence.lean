import BSSquares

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


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

def BSEquivalence (Q : X → X → Prop) (e o a : X) : Prop :=
  (∀ x y, ZRational Q e o x → SameRow Q x y → BSAgree Q e o a x y) ∧
  (∀ x y, ZRational Q e o x → ZRational Q e o y →
    BSAgree Q e o a x y → BSAgree Q e o a y x) ∧
  ∀ x y z, ZRational Q e o x → ZRational Q e o y → ZRational Q e o z →
    BSAgree Q e o a x y → BSAgree Q e o a y z → BSAgree Q e o a x z

theorem bs_equivalence (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a s) (rs : ZRational Q e o s) (na : ¬ ZRational Q e o a) :
    BSEquivalence Q e o a := by
  have ra := ad_axis w aa
  refine ⟨?_,?_,?_⟩
  · intro x y rx eq
    obtain ⟨⟨r,fac⟩,law⟩ := bs_factors w ra na rx
    have hr := (law r fac).1
    obtain ⟨R,rr,_⟩ := am_total w (bs_axis w ra hr) r
    obtain ⟨b,eb,br⟩ := id fac
    exact ⟨r,r,R,fac,⟨b,(ag_rows w am_refl am_refl eq).mp eb,br⟩,rr,r,hr,rr⟩
  · rintro x y _ ry ⟨r,t,l,xr,yt,rt,sq⟩
    exact ⟨t,r,l,yt,xr,aq_comm w rt (bs_axis w ra (((bs_factors w ra na ry).2 t yt).1)),sq⟩
  intro x y z rx ry rz first second
  obtain ⟨r,xr⟩ := (bs_factors w ra na rx).1
  obtain ⟨t,yt⟩ := (bs_factors w ra na ry).1
  obtain ⟨u,zu⟩ := (bs_factors w ra na rz).1
  obtain ⟨ht,nt,_⟩ := (bs_factors w ra na ry).2 _ yt
  have rr := bs_axis w ra ((bs_factors w ra na rx).2 _ xr).1
  have rt := bs_axis w ra ht
  obtain ⟨A,xy,_⟩ := am_total w rr t
  obtain ⟨B,yz,_⟩ := am_total w rt u
  obtain ⟨C,xz,_⟩ := am_total w rr u
  obtain ⟨T,tt,_⟩ := am_total w rt t
  obtain ⟨R,ab,_⟩ := am_total w (am_closed w xy rt) B
  have tc := aq_quad w (aq_comm w xy rt) yz tt xz ab
  have left := (bs_agree w ra na rx ry xr yt xy).mp first
  have right := (bs_agree w ra na ry rz yt zu yz).mp second
  exact ⟨r,u,C,xr,zu,xz,(bs_strip w aa rs na (aq_live w tt nt nt) ⟨t,ht,tt⟩ tc).mp
    ((bs_strip w aa rs na (aq_live w xy ((bs_factors w ra na rx).2 _ xr).2.1 nt) left ab).mpr right)⟩

#print axioms BSEquivalence
#print axioms bs_equivalence
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
