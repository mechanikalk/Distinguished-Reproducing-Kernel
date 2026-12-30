import BYgGrid
import BYgForce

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

/-- The observation must occur at unbounded maximal radii.
    Each tested grid uses the count derived from the specified total. -/
def BYgOften (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B h i : X) (G : X → X → Prop) (W₀ : X → X → (X → X → Prop) → Prop) : Prop :=
  ∀ b, rc_count Q e o b →
    ∃ p m r c, Within Q e o b r ∧ BYgGrid Q e o A B h i G p m r c ∧
      W₀ r c (BYePoint Q e o p m (BBHit Q e o f K L A B p))

/-- A single choice of cutoff works at every layer and at all
    surviving primes. The radius and count need not be chosen again. -/
def BYgLate (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B h : X) (W₀ : X → X → (X → X → Prop) → Prop) : Prop :=
  ∀ b, rc_count Q e o b →
    BVOutside Q e o (fun p => ∃ m r c, Within Q e o b r ∧
      (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → BYgGrid Q e o A B h i G p m r c) ∧
      W₀ r c (BYePoint Q e o p m (BBHit Q e o f K L A B p)))

theorem byg_often (w : rw_marked Q e o f M D P)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (late : BYgLate Q e o f K L A B h W₀) :
    BYgOften Q e o f K L A B h i G W₀ := by
  intro b hb
  obtain ⟨p,_,_,_,m,r,c,br,all,obs⟩ := bv_witness w (late b hb)
  exact ⟨p,m,r,c,br,all i G path,obs⟩

theorem byg_late (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hd : rc_count Q e o d)
    (law : ∀ r c H, rc_count Q e o r → Box Q e o A r → Box Q e o B r → Within Q e o d r →
      (∀ x y, BCeIn Q e o r x y → (H x y ↔ BUPoint Q e o A B x y)) → W₀ r c H) :
    BYgLate Q e o f K L A B h W₀ := by
  intro b hb
  obtain ⟨l,hl,bl,dl⟩ := bzk_gather w hb hd
  refine bv_map (byg_supply w kc lc hA hB mask nh hl) ?_
  rintro p hp ⟨m,r,c,lr,all⟩
  have board := all o _ (bo_begin am_refl)
  obtain ⟨_,_,pp,⟨hr,⟨ar,br,wide⟩,_⟩,_⟩ := board
  exact ⟨m,r,c,within_trans w bl lr,all,law r c _ hr ar br (within_trans w dl lr)
    (fun _ _ pair => bye_point w kc lc hr ar br hp wide pp pair)⟩

#print axioms BYgOften
#print axioms BYgLate
#print axioms byg_often
#print axioms byg_late
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
