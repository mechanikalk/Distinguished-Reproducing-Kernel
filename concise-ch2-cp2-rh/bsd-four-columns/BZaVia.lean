import BZaTurn
import BZaSlope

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {C' D' : X}

/-- Change all four entries together with the same multiplier t. -/
def BZaVia (Q : X → X → Prop) (e o A B C D : X) (F : X → X → X → X → X → Prop)
    (a b c d t s : X) : Prop :=
  ∃ a₁ b₁ c₁ d₁, BZaRise Q e o t a A a₁ ∧ BZaRise Q e o t b B b₁ ∧
    BZaRise Q e o t c C c₁ ∧ BZaRise Q e o t d D d₁ ∧ F a₁ b₁ c₁ d₁ s

theorem bza_rise_at (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ab : BVAt Q e o p a b) (left : BZaRise Q e o t a A a₁)
    (right : BZaRise Q e o t b A b₁) : BVAt Q e o p a₁ b₁ := by
  obtain ⟨_,ta,ax⟩ := left
  obtain ⟨_,tb,bx⟩ := right
  exact bv_add w hp ab (bv_equal w hp (am_congr w tb ta am_refl am_refl)) ax bx

theorem bza_via_rows (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hC : Whole Q e o C') (hD : Whole Q e o D')
    (data : BZaRows Q e o p F₄) (ht : rc_count Q e o t) :
    BZaRows Q e o p (fun a b c d => BZaVia Q e o A B C' D' F₄ a b c d t) := by
  refine ⟨?_,?_,?_⟩
  · intro a b c d ha hb hc hd
    obtain ⟨a₁,aa⟩ := bza_rise w ht ha hA
    obtain ⟨b₁,bb⟩ := bza_rise w ht hb hB
    obtain ⟨c₁,cc⟩ := bza_rise w ht hc hC
    obtain ⟨d₁,dd⟩ := bza_rise w ht hd hD
    obtain ⟨s,last⟩ := data.1 _ _ _ _ (bza_rise_whole w ht ha hA aa)
      (bza_rise_whole w ht hb hB bb) (bza_rise_whole w ht hc hC cc)
      (bza_rise_whole w ht hd hD dd)
    exact ⟨s,a₁,b₁,c₁,d₁,aa,bb,cc,dd,last⟩
  · rintro a b c d s ha hb hc hd ⟨_,_,_,_,aa,bb,cc,dd,last⟩
    exact data.2.1 _ _ _ _ s (bza_rise_whole w ht ha hA aa) (bza_rise_whole w ht hb hB bb)
      (bza_rise_whole w ht hc hC cc) (bza_rise_whole w ht hd hD dd) last
  rintro a b c d a' b' c' d' x y ha hb hc hd ha' hb' hc' hd' ab bc cd de
    ⟨_,_,_,_,aa,bb,cc,dd,left⟩ ⟨_,_,_,_,aa',bb',cc',dd',right⟩
  exact data.2.2 _ _ _ _ _ _ _ _ x y
    (bza_rise_whole w ht ha hA aa) (bza_rise_whole w ht hb hB bb)
    (bza_rise_whole w ht hc hC cc) (bza_rise_whole w ht hd hD dd)
    (bza_rise_whole w ht ha' hA aa') (bza_rise_whole w ht hb' hB bb')
    (bza_rise_whole w ht hc' hC cc') (bza_rise_whole w ht hd' hD dd')
    (bza_rise_at w hp ab aa aa') (bza_rise_at w hp bc bb bb')
    (bza_rise_at w hp cd cc cc') (bza_rise_at w hp de dd dd') left right

/-- The four coefficient scans and the multiplier scan use the same
    readings in either order. -/
theorem bza_via (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hC : Whole Q e o C') (hD : Whole Q e o D')
    (data : BZaRows Q e o p F₄) : BZaAcross Q e o p (BZaVia Q e o A B C' D' F₄) := by
  have rows := fun t ht => bza_via_rows (t:=t) w hp hA hB hC hD data ht
  refine ⟨rows,?_⟩
  intro a b c d ha hb hc hd
  refine ⟨fun t ht => (rows t ht).1 a b c d ha hb hc hd,
    fun t s ht => (rows t ht).2.1 a b c d s ha hb hc hd,?_⟩
  rintro t u x y ht tu ⟨_,_,_,_,aa,bb,cc,dd,left⟩ ⟨_,_,_,_,aa',bb',cc',dd',right⟩
  have hu := count_move w ht tu
  exact data.2.2 _ _ _ _ _ _ _ _ x y
    (bza_rise_whole w ht ha hA aa) (bza_rise_whole w ht hb hB bb)
    (bza_rise_whole w ht hc hC cc) (bza_rise_whole w ht hd hD dd)
    (bza_rise_whole w hu ha hA aa') (bza_rise_whole w hu hb hB bb')
    (bza_rise_whole w hu hc hC cc') (bza_rise_whole w hu hd hD dd')
    (bv_equal w hp (am_rev (bza_rise_same w tu am_refl am_refl aa aa')))
    (bv_equal w hp (am_rev (bza_rise_same w tu am_refl am_refl bb bb')))
    (bv_equal w hp (am_rev (bza_rise_same w tu am_refl am_refl cc cc')))
    (bv_equal w hp (am_rev (bza_rise_same w tu am_refl am_refl dd dd'))) left right

#print axioms BZaVia
#print axioms bza_rise_at
#print axioms bza_via_rows
#print axioms bza_via
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
