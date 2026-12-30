import BWyTerm
import BPgPrime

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- One exclusion and one scale for all positive powers on a layer. -/
def BCdGood (Q : X → X → Prop) (e o A B h : X) (G : X → X → Prop) (t g : X) : Prop :=
  ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t → ¬ CountDvd Q e o p h ∧
    ∀ N, BUCount Q e o A B p N → rc_count Q e o N ∧ ¬ SameRow Q N o ∧
      ∀ i a d y, rpow_at Q e o p i a → am_mul Q e o p a d → G d y →
        ∃ s u v, IntrinsicSum Q y s d ∧ rc_count Q e o s ∧ am_mul Q e o N a u ∧
          am_mul Q e o g s v ∧ Within Q e o u v

/-- Clearing the same column with k = l g. The count u satisfies
    N (u + l a) = k (d - y), where d = p a and y = G(d). -/
def BCdPay (Q : X → X → Prop) (e o l k N a d y u : X) : Prop :=
  ∃ s α γ η, IntrinsicSum Q y s d ∧ am_mul Q e o l a α ∧
    IntrinsicSum Q u α γ ∧ am_mul Q e o N γ η ∧ am_mul Q e o k s η

/-- The value is zero off the retained powers and padded by zero beyond
    the clearing. All grid counts through the endpoint are covered. -/
def BCdCredit (Q : X → X → Prop) (e o A B : X) (G : X → X → Prop) (t l k d u : X) : Prop :=
  ((¬ BNpPower Q e o d ∨ ¬ BSpAvoid Q e o t d) ∧ SameRow Q u o) ∨
    (BSpAvoid Q e o t d ∧ ∃ p i a y N, CountPrime Q e o p ∧ rpow_at Q e o p i a ∧
      am_mul Q e o p a d ∧ G d y ∧ BUCount Q e o A B p N ∧
      ((¬ CountDvd Q e o N l ∧ SameRow Q u o) ∨
        (CountDvd Q e o N l ∧ BCdPay Q e o l k N a d y u)))

theorem bcd_pay (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hg : rc_count Q e o g) (hl : rc_count Q e o l)
    (lg : am_mul Q e o l g k) (Nl : CountDvd Q e o N l)
    (ys : IntrinsicSum Q y s d) (hs : rc_count Q e o s)
    (Na : am_mul Q e o N a i) (gs : am_mul Q e o g s j) (ij : Within Q e o i j) :
    ∃ u, BCdPay Q e o l k N a d y u ∧ rc_count Q e o u := by
  obtain ⟨q,hq,Nq⟩ := Nl
  obtain ⟨α,_,la⟩ := cd_mul w hl ha
  obtain ⟨γ,_,qj⟩ := cd_mul w hq (count_mul w hg hs gs)
  obtain ⟨η,_,ks⟩ := cd_mul w (count_mul w hl hg lg) hs
  have qi := bhc_assoc w (aq_comm w Nq (cd_axis w hq)) Na la
  obtain ⟨u,hu,au⟩ := be_mono w hq ij qi qj
  exact ⟨u,⟨s,α,γ,η,ys,la,an_swap w au,bhc_assoc w Nq qj (bhc_assoc w lg gs ks),ks⟩,hu⟩

theorem bcd_power (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pa : rpow_at Q e o p i a) (pd : am_mul Q e o p a d) :
    BNpPower Q e o d := by
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  exact ⟨p,j,hp,rpow_succ pa ij pd,roc_live w (rpow_count pa) ij⟩

#print axioms BCdGood
#print axioms BCdPay
#print axioms BCdCredit
#print axioms bcd_pay
#print axioms bcd_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
