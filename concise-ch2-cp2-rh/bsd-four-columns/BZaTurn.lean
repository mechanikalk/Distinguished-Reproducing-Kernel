import BZaRows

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

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

/-- A common extra scan, either before or after a coefficient scan. -/
def BZaTurn (Q : X → X → Prop) (e o p : X) (F : X → X → X → X → X → X → Prop)
    (_a b c d i s : X) : Prop := BYzSum Q e o p (fun x => F b c d x i) s

def BZaAcross (Q : X → X → Prop) (e o p : X) (F : X → X → X → X → X → X → Prop) : Prop :=
  (∀ i, rc_count Q e o i → BZaRows Q e o p (fun a b c d => F a b c d i)) ∧
    ∀ a b c d, Whole Q e o a → Whole Q e o b → Whole Q e o c → Whole Q e o d → BYzData Q e o (F a b c d)

theorem bza_turn (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (law : BZaAcross Q e o p F₅) : BZaAcross Q e o p (BZaTurn Q e o p F₅) := by
  refine ⟨fun i hi => bza_fold w hp (law.1 i hi),?_⟩
  intro a b c d _ hb hc hd
  exact byz_sums (R':=fun i x => F₅ b c d x i) w
    (fun i hi => bza_last w hp (law.1 i hi) hb hc hd)
    (fun x hx => law.2 b c d x hb hc hd (.inl hx)) hp.1

theorem bza_run (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (law : BZaAcross Q e o p F₅) :
    BZaRows Q e o p (fun a b c d => BYzSum Q e o p (F₅ a b c d)) := by
  refine ⟨fun _ _ _ _ ha hb hc hd => byz_exist w (law.2 _ _ _ _ ha hb hc hd) hp.1,
    fun _ _ _ _ _ ha hb hc hd => bo_signed w (byz_step w (law.2 _ _ _ _ ha hb hc hd)),?_⟩
  intro a b c d A B C D s t ha hb hc hd hA hB hC hD aa bb cc dd left right
  exact byz_match w (law.2 _ _ _ _ hA hB hC hD)
    (fun _ _ _ hi => (law.1 _ hi).2.2 _ _ _ _ _ _ _ _ _ _ ha hb hc hd hA hB hC hD aa bb cc dd)
    left right

/-- Comparing the two orders survives one more coefficient scan. -/
theorem bza_pass (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (law : BZaAcross Q e o p F₅) (data : BZaRows Q e o p G₄)
    (eq : ∀ a b c d s t, Whole Q e o a → Whole Q e o b → Whole Q e o c → Whole Q e o d →
      BYzSum Q e o p (F₅ a b c d) s → G₄ a b c d t → SameRow Q s t) :
    ∀ a b c d s t, Whole Q e o a → Whole Q e o b → Whole Q e o c → Whole Q e o d →
      BYzSum Q e o p (BZaTurn Q e o p F₅ a b c d) s →
      BZaFold Q e o p G₄ a b c d t → SameRow Q s t := by
  intro a b c d s t _ hb hc hd first last
  obtain ⟨v,mid⟩ := byz_exist w (bza_last w hp (bza_run w hp law) hb hc hd) hp.1
  have swap := byz_swap (R':=fun i x => F₅ b c d x i) w
    (fun i hi => bza_last w hp (law.1 i hi) hb hc hd)
    (fun x hx => law.2 _ _ _ _ hb hc hd (.inl hx)) hp.1 hp.1 first mid
  exact am_trans swap (byz_match w (bza_last w hp data hb hc hd)
    (fun _ _ _ hx => eq _ _ _ _ _ _ hb hc hd (.inl hx)) mid last)

#print axioms BZaTurn
#print axioms BZaAcross
#print axioms bza_turn
#print axioms bza_run
#print axioms bza_pass
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
