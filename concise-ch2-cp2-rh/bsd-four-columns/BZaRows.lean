import BZaCell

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

/-- Total signed measurements invariant under a change of the
    representatives of any of the four entries. -/
def BZaRows (Q : X → X → Prop) (e o p : X) (F : X → X → X → X → X → Prop) : Prop :=
  (∀ a b c d, Whole Q e o a → Whole Q e o b → Whole Q e o c → Whole Q e o d → ∃ s, F a b c d s) ∧
  (∀ a b c d s, Whole Q e o a → Whole Q e o b → Whole Q e o c → Whole Q e o d → F a b c d s → Whole Q e o s) ∧
  ∀ a b c d a₁ b₁ c₁ d₁ s t, Whole Q e o a → Whole Q e o b → Whole Q e o c → Whole Q e o d →
    Whole Q e o a₁ → Whole Q e o b₁ → Whole Q e o c₁ → Whole Q e o d₁ →
    BVAt Q e o p a a₁ → BVAt Q e o p b b₁ → BVAt Q e o p c c₁ → BVAt Q e o p d d₁ →
    F a b c d s → F a₁ b₁ c₁ d₁ t → SameRow Q s t

/-- Sum over the final entry and shift the remaining three places.
    Four repetitions traverse all four entries once. -/
def BZaFold (Q : X → X → Prop) (e o p : X) (F : X → X → X → X → X → Prop)
    (_a b c d s : X) : Prop :=
  BYzSum Q e o p (F b c d) s

def BZaSum (Q : X → X → Prop) (e o p : X) (F : X → X → X → X → X → Prop)
    (s : X) : Prop :=
  BZaFold Q e o p (BZaFold Q e o p (BZaFold Q e o p (BZaFold Q e o p F))) o o o o s

theorem bza_last (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (data : BZaRows Q e o p F₄) (ha : Whole Q e o a) (hb : Whole Q e o b) (hc : Whole Q e o c) :
    BYzData Q e o (F₄ a b c) := by
  refine ⟨fun _ hi => data.1 a b c _ ha hb hc (.inl hi),
    fun _ _ hi => data.2.1 a b c _ _ ha hb hc (.inl hi),?_⟩
  intro i j x y hi ij
  exact data.2.2 _ _ _ _ _ _ _ _ x y ha hb hc (.inl hi) ha hb hc (.inl (count_move w hi ij))
    (bv_equal w hp am_refl) (bv_equal w hp am_refl) (bv_equal w hp am_refl) (bv_equal w hp (am_rev ij))

theorem bza_fold (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) (data : BZaRows Q e o p F₄) :
    BZaRows Q e o p (BZaFold Q e o p F₄) := by
  refine ⟨fun _ _ _ _ _ hb hc hd => byz_exist w (bza_last w hp data hb hc hd) hp.1,
    fun _ _ _ _ _ _ hb hc hd => bo_signed w (byz_step w (bza_last w hp data hb hc hd)),?_⟩
  intro a b c d a₁ b₁ c₁ d₁ s t _ hb hc hd _ hB hC hD _ bb cc dd left right
  exact byz_match w (bza_last w hp data hB hC hD)
    (fun _ _ _ hi => data.2.2 _ _ _ _ _ _ _ _ _ _ hb hc hd (.inl hi) hB hC hD (.inl hi)
      bb cc dd (bv_equal w hp am_refl)) left right

theorem bza_outer (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) (data : BZaRows Q e o p F₄) :
    BYzData Q e o (BZaFold Q e o p (BZaFold Q e o p (BZaFold Q e o p F₄)) o o o) :=
  bza_last w hp (bza_fold w hp (bza_fold w hp (bza_fold w hp data)))
    (.inl (rc_null am_refl)) (.inl (rc_null am_refl)) (.inl (rc_null am_refl))

theorem bza_exists (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) (data : BZaRows Q e o p F₄) :
    ∃ s, BZaSum Q e o p F₄ s :=
  byz_exist w (bza_outer w hp data) hp.1

#print axioms BZaRows
#print axioms BZaFold
#print axioms BZaSum
#print axioms bza_last
#print axioms bza_fold
#print axioms bza_outer
#print axioms bza_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
