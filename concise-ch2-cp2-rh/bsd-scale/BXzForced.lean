import BXzFixed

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

/-- Four entries suffice to recover the entire change of coordinates.
    Only the two proposed coordinate multipliers need to be rational. -/
theorem bxz_forced (w : rw_marked Q e o f M D P)
    (hA : Aligned Q e A) (hE : Aligned Q e E)
    (ha : ZRational Q e o a) (na : ¬ SameRow Q a o)
    (hb : ZRational Q e o b) (nb : ¬ SameRow Q b o)
    (hd : Aligned Q e d) (two : IntrinsicSum Q e e p) :
    (BXzTest Q e o A B E J a b d o o ∧ BXzTest Q e o A B E J a b d o e ∧
     BXzTest Q e o A B E J a b d e o ∧ BXzTest Q e o A B E J a b d p o) ↔
    ∃ r c, BXzScale Q e o A B E J r a b c d := by
  constructor
  · rintro ⟨base,vert,first,second⟩
    have ar := zr_axis w ha
    have br := zr_axis w hb
    obtain ⟨dB,bb⟩ := bxz_vertical w hA hE ar br hd base vert
    obtain ⟨c,aa,ac,cA⟩ := bxz_fixed w hA hE ar na br dB two first second
    obtain ⟨r,ax⟩ := by_div w ar na b
    have hr := bp_div w ha hb na ax
    have nr : ¬ SameRow Q r o := fun ro => nb ((am_zero w ax).mpr (.inr ro))
    have ra := aq_comm w ax (zr_axis w hr)
    obtain ⟨s,rr,_⟩ := am_total w (zr_axis w hr) r
    obtain ⟨_,sc,_⟩ := am_total w (am_closed w rr (zr_axis w hr)) c
    have eq := am_congr w (aq_quad w rr aa ra ra sc) bb am_refl am_refl
    have sa := ho_cancel w (aq_live w aa na na) (am_move w sc am_refl am_refl eq) ac
    exact ⟨r,c,hr,nr,am_move w rr am_refl am_refl sa,ra,aa,bb,cA,dB⟩
  rintro ⟨r,c,ch⟩
  have all : ∀ x y, BXzTest Q e o A B E J a b d x y :=
    fun _ _ _ _ _ _ => bxz_error w ch
  exact ⟨all o o,all o e,all e o,all p o⟩

/-- In particular even the underlying multiplier cannot vary. -/
theorem bxz_single (w : rw_marked Q e o f M D P)
    (left : BXzScale Q e o A B E J r a b c d)
    (right : BXzScale Q e o A B E J s a b t u) : SameRow Q r s := by
  exact ho_cancel w (aq_live w left.2.2.1 left.2.1 left.2.1) left.2.2.2.1 right.2.2.2.1

#print axioms bxz_forced
#print axioms bxz_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
