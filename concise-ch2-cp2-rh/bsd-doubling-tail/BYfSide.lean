import BYfFar
import BYfCover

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

/-- A possible one-sided bound on the original totals. This is a
    test on a row, never an admissibility condition on the equation. -/
def BYfSide (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∃ a c b, (SameRow Q a e ∨ IntrinsicSum Q a e o) ∧ rc_count Q e o c ∧ rc_count Q e o b ∧
    ∀ i u x l y t z, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o b i →
      BOTotal Q e o F i u → am_mul Q e o a u x → BYfWeight Q e o i l →
      am_mul Q e o l x y → am_mul Q e o i i t → am_mul Q e o c t z → Within Q e o y z

theorem byf_side (w : rw_marked Q e o f M D P) (side : BYfSide Q e o F)
    (hm : rc_count Q e o m) :
    ∃ k c b, (SameRow Q k m ∨ IntrinsicSum Q k m o) ∧ Whole Q e o k ∧
      rc_count Q e o c ∧ rc_count Q e o b ∧
      ∀ i u x l y t z, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o b i →
        BOTotal Q e o F i u → am_mul Q e o k u x → BYfWeight Q e o i l →
        am_mul Q e o l x y → am_mul Q e o i i t → am_mul Q e o c t z → Within Q e o y z := by
  obtain ⟨a,d,b,sign,hd,hb,bound⟩ := side
  have ha : Whole Q e o a := by
    rcases sign with ae|neg
    · exact .inl (count_move w (count_one w) (am_rev ae))
    exact .inr ⟨e,count_one w,an_swap w neg⟩
  obtain ⟨k,ma,_⟩ := am_total w (cd_axis w hm) a
  have km : SameRow Q k m ∨ IntrinsicSum Q k m o := by
    rcases sign with ae|neg
    · exact .inl (am_congr w ma (am_one_right w (cd_axis w hm)) am_refl ae)
    exact .inr (ag_distrib w neg ma (am_one_right w (cd_axis w hm)) (am_zero_right w (cd_axis w hm)))
  have hk := whole_mul w (.inl hm) ha ma
  obtain ⟨c,hc,md⟩ := cd_mul w hm hd
  refine ⟨k,c,b,km,hk,hc,hb,?_⟩
  intro i u x l y t z hi ni bi read ku weight lx ii ct
  obtain ⟨v,au,_⟩ := am_total w (am_star_axis w (whole_real w ha)) u
  obtain ⟨s,lv,_⟩ := am_total w (ad_axis w lx) v
  obtain ⟨r,_,dt⟩ := cd_mul w hd (count_mul w hi hi ii)
  exact be_mono w hm (bound i u v l s t r hi ni bi read au weight lv ii dt)
    (packet_commute w lv (bhc_assoc w ma au ku) lx) (bhc_assoc w md dt ct)

#print axioms BYfSide
#print axioms byf_side
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
