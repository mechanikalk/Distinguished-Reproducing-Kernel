import BWyTransferBase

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

/-- Enlarge a requested exclusion by the mask and the primes through
    twice the next depth. Use the same prime two in the omitted column
    and in the cutoff. -/
theorem bwy_transfer_cut (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hj : rc_count Q e o j) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ r k u, IntrinsicSum Q e e r ∧ CountPrime Q e o r ∧ CountDvd Q e o r h ∧
      am_mul Q e o r j k ∧ rc_count Q e o u ∧ ¬ SameRow Q u o ∧ CountDvd Q e o t u ∧
      ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p u →
        ¬ CountDvd Q e o p h ∧ Smaller Q e o k p := by
  obtain ⟨hh,⟨r,two,hr,cut⟩,_⟩ := (bu_mask w hA hB).2 h mask
  obtain ⟨k,hk,rj⟩ := cd_mul w hr.1 hj
  obtain ⟨d,hd,nd,early⟩ := count_common_multiple w hk
  obtain ⟨s,hs,hd'⟩ := cd_mul w hh hd
  obtain ⟨u,hu,ts⟩ := cd_mul w ht hs
  have su : CountDvd Q e o s u := ⟨t,ht,aq_comm w ts (cd_axis w hs)⟩
  refine ⟨r,k,u,two,hr,cut,rj,hu,aq_live w ts nt (aq_live w hd' nh nd),⟨s,hs,ts⟩,?_⟩
  intro p hp miss
  have ps : ¬ CountDvd Q e o p s := fun div => miss (cd_trans w div su)
  refine ⟨fun ph => ps (cd_trans w ph ⟨d,hd,hd'⟩),?_⟩
  exact (bds_bound w (.inl hp.1) hk).resolve_right
    (fun pk => ps (cd_trans w (early p hp.1 hp.2.1 pk)
      ⟨h,hh,aq_comm w hd' (cd_axis w hd)⟩))

#print axioms bwy_transfer_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
