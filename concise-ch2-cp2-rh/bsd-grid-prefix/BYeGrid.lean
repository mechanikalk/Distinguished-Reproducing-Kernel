import BYeSpan
import BYeEnd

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

/-- The projected scan exists on every prefix, observes each bounded
    span, and fixes the signed increment at every depth at its last index. -/
def BYeGrid (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B h p m : X) : Prop :=
  (∀ t, rc_count Q e o t → Within Q e o t m →
    ∃ c s, CountRead Q e o (BBHit Q e o f K L A B p) t c s ∧
      ∀ u b r, SameRow Q t u → CountRead Q e o (BBHit Q e o f K L A B p) u b r →
        SameRow Q c b ∧ SameRow Q s r) ∧
  (∀ r, rc_count Q e o r → Box Q e o A r → Box Q e o B r → BCeWide Q e o r p →
    ∀ C t, BZkRead Q e o r C (BYePoint Q e o p m (BBHit Q e o f K L A B p)) t ↔
      BZkRead Q e o r C (BUPoint Q e o A B) t) ∧
  ∀ c s, CountRead Q e o (BBHit Q e o f K L A B p) m c s →
    ∀ i G r, BORepeat Q e o (BUCoeff Q e o A B h) i G → IntrinsicSum Q p i r →
      ∀ v, BGdJump Q e o (BOTotal Q e o G) p v ↔ IntrinsicSum Q c v r

theorem bye_grid (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h)
    (pp : am_mul Q e o p p m) : BYeGrid Q e o f K L A B h p m :=
  ⟨fun _ ht _ => bye_scan w kc lc hA hB hp ht,
   fun _ hr ar br wide => bye_window w kc lc hr ar br hp wide pp,
   fun _ _ scan _ _ _ path pi => bye_end w kc lc hA hB mask hp ph pp scan path pi⟩

#print axioms BYeGrid
#print axioms bye_grid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
