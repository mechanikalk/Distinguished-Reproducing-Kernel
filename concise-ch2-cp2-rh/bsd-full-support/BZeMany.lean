import BZeFresh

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

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- Even after discarding every prime of any r ≤ n, the surviving
    divisor a of t exceeds n^k and has more than k prime factors. -/
def BZeMany (Q : X → X → Prop) (e o n k t : X) : Prop :=
  ∃ v i, rpow_at Q e o n k v ∧ Smaller Q e o v t ∧
    CountLength Q e o t i ∧ Smaller Q e o k i ∧
    ∀ r, rc_count Q e o r → ¬ SameRow Q r o → Within Q e o r n →
      ∃ a b g, rc_count Q e o a ∧ rc_count Q e o b ∧ am_mul Q e o a b t ∧
        CountDvd Q e o b r ∧
        (∀ p, CountPrime Q e o p →
          (CountDvd Q e o p a ↔ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p r)) ∧
        Smaller Q e o v a ∧ CountLength Q e o a g ∧ Smaller Q e o k g

theorem bze_many (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hk : rc_count Q e o k)
    (first : BZdFirst Q e o n j d t u y l G)
    (power : rpow_at Q e o n k v) (nv : am_mul Q e o n v z)
    (high : Smaller Q e o z t) :
    BZeMany Q e o n k t := by
  have hv := bmo_count w hn power
  have vt := bh_then w (be_mono w hv (be_pos w hn nn) (am_one_right w (cd_axis w hv))
    (aq_comm w nv (cd_axis w hv))) high
  obtain ⟨i,len,ki⟩ := bzd_length w hn nn hk first power vt
  refine ⟨v,i,power,vt,len,ki,?_⟩
  intro r hr nr rn
  obtain ⟨a,b,ha,hb,ab,avoid,br⟩ := bze_fresh w hn first hr
  have bn := within_trans w (divisor_within w hb nr br) rn
  have va := (bds_bound w (.inl ha) hv).resolve_right (fun av =>
    read_no_back w high (bmo_mul w hb hv bn av (aq_comm w ab (cd_axis w hb)) nv))
  have div : CountDvd Q e o a t := ⟨b,hb,ab⟩
  obtain ⟨g,ag,kg⟩ := bze_length w hn nn hk first ha div power va
  refine ⟨a,b,g,ha,hb,ab,br,?_,va,ag,kg⟩
  intro p hp
  exact ⟨fun hit => ⟨cd_trans w hit div,avoid p hp hit⟩,
    fun hit => (count_euclid w hp ha hb ab hit.1).resolve_right
      (fun pb => hit.2 (cd_trans w pb br))⟩

#print axioms BZeMany
#print axioms bze_many
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
