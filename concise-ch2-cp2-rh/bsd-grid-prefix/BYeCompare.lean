import BYeMatch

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

/-- Only four position sums and one common second difference are
    compared. The two depth witnesses need not have been chosen together. -/
def BYeCompare (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B h p t s k : X) : Prop :=
  ∀ E J, BGdRange Q e o p E → BGdRange Q e o p J →
    let matchBoth := BYeClose Q e o (BBHit Q e o f K L A B p) (BBHit Q e o f K L E J p) t k ∧
      BYeClose Q e o (BBHit Q e o f K L A B p) (BBHit Q e o f K L E J p) s k
    (matchBoth ↔ SameRow Q A E ∧ SameRow Q B J) ∧
    (matchBoth → ∀ g, BUMask Q e o E J g →
      SameRow Q h g ∧ (∀ n y, BUCoeff Q e o A B h n y ↔ BUCoeff Q e o E J g n y) ∧
      ∀ i j G I, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        BORepeat Q e o (BUCoeff Q e o E J g) j I →
        ∀ v, BGdJump Q e o (BOTotal Q e o G) p v → BGdJump Q e o (BOTotal Q e o I) p v →
          SameRow Q i j ∧ (∀ n y, BOTotal Q e o G n y ↔ BOTotal Q e o I n y) ∧
          (∀ C, BUChain Q e o A B i C → ∃ H, BUChain Q e o E J j H ∧ ∀ x, C x ↔ H x) ∧
          (BUIndependent Q e o A B i ↔ BUIndependent Q e o E J j) ∧
          (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BOFades Q e o (BUCoeff Q e o E J g) j))

theorem bye_compare (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (hp : CountPrime Q e o p)
    (left : BYeColumn Q e o A B p m x t) (right : BYeColumn Q e o A B p m u s)
    (pins : BGdPins Q e o f K L A B p t s)
    (hk : rc_count Q e o k) (kk : IntrinsicSum Q k k r)
    (rr : IntrinsicSum Q r r l) (lm : Within Q e o l m) :
    BYeCompare Q e o f K L A B h p t s k := by
  intro E J er jr
  refine ⟨bye_match w kc lc hA hB hp left right pins hk kk rr lm er jr,?_⟩
  rintro ⟨first,second⟩ g other
  have one := bye_close w kc lc left.1 ((bb_hit w kc lc).mpr left.2.2.2.2.2) kk rr lm first
  have two := bye_close w kc lc right.1 ((bb_hit w kc lc).mpr right.2.2.2.2.2) kk rr lm second
  obtain ⟨hg,coeff,both⟩ := bgd_same w hA hB mask hp pins E J er jr one two g other
  refine ⟨hg,coeff,?_⟩
  intro i j G I path alt v a b
  obtain ⟨depth,eq⟩ := both i j G I path alt
  have ij := depth.mp ⟨v,a,b⟩
  obtain ⟨chains,rank,_,totals,fade⟩ := eq ij
  exact ⟨ij,totals,chains,rank,fade⟩

#print axioms BYeCompare
#print axioms bye_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
