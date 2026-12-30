import BYeScan
import BGdJump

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

/-- At the last prefix, the same first output determines the second
    difference of the signed double total at every depth. -/
theorem bye_end (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h)
    (pp : am_mul Q e o p p m)
    (scan : CountRead Q e o (BBHit Q e o f K L A B p) m c s)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (pi : IntrinsicSum Q p i r) :
    ∀ v, BGdJump Q e o (BOTotal Q e o G) p v ↔ IntrinsicSum Q c v r := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  obtain ⟨u,cu⟩ := (an_group w).reversible.onto c p
  have old := (bb_label w kc lc hA hB ((bu_mask w hA hB).2 h mask).1 hp ph).mp
    ⟨m,c,s,pp,scan,cu⟩
  obtain ⟨a,ga⟩ := data.1 p hp.1 hp.2.1
  have ui := bo_prime w src (bu_start am_refl am_refl) path hp old ga
  have ca := az_rotate w cu ui pi
  intro v
  exact (bgd_jump w data hp ga).trans
    ⟨fun av => (ag_rows w am_refl av am_refl).mp ca,fun cv => (an_group w).cancel ca cv am_refl⟩

#print axioms bye_end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
