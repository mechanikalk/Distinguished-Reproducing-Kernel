import BYgOne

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

variable {W₀ : X → X → (X → X → Prop) → Prop}

/-- Keep an actual earlier increase at the same primes as any
    eventual comparison, with the same capacity and observations. -/
theorem byg_pin (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pt : BUPoint Q e o A B x y) (no : ¬ BZkBox Q e o A B C x)
    (late : BYgLate Q e o f K L A B h W₀) :
    BYgLate Q e o f K L A B h (fun r c H => BYgOne Q e o C x r c H ∧ W₀ r c H) := by
  obtain ⟨s,hs,pair⟩ := bce_clear w pt.1 pt.2.1
  intro b hb
  obtain ⟨l,hl,bl,sl⟩ := bzk_gather w hb hs
  refine bv_map (late l hl) ?_
  rintro p hp ⟨m,r,c,lr,all,obs⟩
  obtain ⟨_,_,pp,⟨hr,⟨ar,br,wide⟩,_⟩,_⟩ := all o _ (bo_begin am_refl)
  exact ⟨m,r,c,within_trans w bl lr,all,byg_insert w hr ar br
    (fun _ _ xy => bye_point w kc lc hr ar br hp wide pp xy)
    pt (bce_extend w (within_trans w sl lr) pair) no,obs⟩

#print axioms byg_pin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
