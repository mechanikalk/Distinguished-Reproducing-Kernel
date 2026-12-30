import BXzHorizontal
import BXzLinear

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The two positive horizontal readings separate the cubic term
    from the linear one. -/
theorem bxz_fixed (w : rw_marked Q e o f M D P)
    (hA : Aligned Q e A) (hE : Aligned Q e E)
    (ha : Aligned Q e a) (na : ¬ SameRow Q a o) (hb : Aligned Q e b)
    (dB : am_mul Q e o d B J) (two : IntrinsicSum Q e e p)
    (first : BXzTest Q e o A B E J a b d e o)
    (second : BXzTest Q e o A B E J a b d p o) :
    ∃ c, am_mul Q e o a a c ∧ am_mul Q e o a c d ∧ am_mul Q e o c A E := by
  have hd := ad_axis w dB
  obtain ⟨c,aa,_⟩ := am_total w ha a
  obtain ⟨l,ac,_⟩ := am_total w ha c
  have cube : hs_cube Q e o a l := ⟨c,aa,ac⟩
  obtain ⟨i,Ea,_⟩ := am_total w hE a
  obtain ⟨j,dA,_⟩ := am_total w hd A
  have hc := am_closed w aa ha
  have hl := am_closed w ac hc
  have hi := am_closed w Ea ha
  have hj := am_closed w dA hA
  obtain ⟨u,li,dj⟩ := bxz_horizontal w hA ha hb dB cube Ea dA
    (show hs_cube Q e o e e from ⟨e,am_one_left,am_one_left⟩)
    (am_one_right w hl) (am_one_right w hd) (am_one_right w hi) (am_one_right w hj) first
  have hp := cd_axis w (rc_succ (count_one w) two)
  obtain ⟨k,pk,_⟩ := denominator_cube w hp
  obtain ⟨q,pp,pq⟩ := id pk
  have hk := am_closed w pq (am_closed w pp hp)
  obtain ⟨x,lx,_⟩ := am_total w hl k
  obtain ⟨y,dy,_⟩ := am_total w hd k
  obtain ⟨s,is',_⟩ := am_total w hi p
  obtain ⟨t,jt,_⟩ := am_total w hj p
  obtain ⟨v,xs,yt⟩ := bxz_horizontal w hA ha hb dB cube Ea dA pk lx dy is' jt second
  obtain ⟨ld,ij⟩ := bxz_linear w two pk li dj (aq_comm w lx hk) (aq_comm w dy hk)
    (aq_comm w is' hp) (aq_comm w jt hp) xs yt
  have ad := am_move w ac am_refl am_refl ld
  obtain ⟨_,cA,_⟩ := am_total w hc A
  have eq := (am_cancel w na (bhc_assoc w ad cA dA) (aq_comm w Ea ha)).mpr (am_rev ij)
  exact ⟨c,aa,ad,am_move w cA am_refl am_refl eq⟩

#print axioms bxz_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
