import HRSlope

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop}
variable {F : (α → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (α → X) → (α → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

variable {U V χ θ : α → X} {ν : α}
variable {l w' d' z' s' v' c' y' j' r' t' x' h' q' u' a' b' g' m' n' k'₀ : X}

variable {J : ((X → X → X) × α × α) → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}

variable {Φ Ρ Ψ Ω Δ Λ Ξ Γ : ((X → X → X) × α × α) → X}

/-- The same graph gives the old spectral test, a pairing between
    shifts and one measured first variation at each blank reading. -/
def HRLaw (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i q : X)
    (W : X → X → X → (X → X → X → Prop) → Prop)
    {α : Type} (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A : X → X → (α → X) → (α → X) → Prop) : Prop :=
  HQLaw Q e o K L i q W I F ι A ∧
  (∀ d z, am_mul Q e o d d z → ∀ c,
    HQRead Q e o (HQTrial Q e o K L d I F A) q c ↔
      ∃ x Φ Ρ, HRFixed Q e o I F ι A z q c x Φ Ρ) ∧
  ∀ J H N, HQTwin Q e o I F ι A J H N →
    (∀ z s c c' x x' Φ Ρ Ψ Ω, HRFixed Q e o I F ι A z q c x Φ Ρ →
      HRFixed Q e o I F ι A s q c' x' Ψ Ω → ∀ z', am_star Q e o s z' →
      ∃ m l r, HRPair Q e o H Φ Ψ m ∧ ap_value Q e o c x' l ∧ ap_value Q e o x c' r ∧
        HRBalance Q e o z z' m l r) ∧
    ∀ d z, am_mul Q e o d d z →
      (∀ x Φ Ρ, HRFixed Q e o I F ι A z q o x Φ Ρ →
        HRResponse Q e o I F ι A J H z x Φ ∧ ∃ m t, HRSlope Q e o I F ι A H z x Φ m t) ∧
      ∀ x x' Φ Ρ Ψ Ω m t n s, HRFixed Q e o I F ι A z q o x Φ Ρ →
        HRFixed Q e o I F ι A z q o x' Ψ Ω →
        HRSlope Q e o I F ι A H z x Φ m t → HRSlope Q e o I F ι A H z x' Ψ n s →
        SameRow Q x x' ∧ SameRow Q m n ∧ SameRow Q t s

theorem hr_law (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (copy : HNCopy Q e o K L i q W I F ι A B) (drive : HRDrive Q e o I F A) :
    HRLaw Q e o K L i q W I F ι A := by
  have ready := copy.2.1
  have head := ready.2.2.1
  refine ⟨hq_law w hi k' l' copy,fun _ _ dd _ => hr_read w k' l' dd ready.1,?_⟩
  intro J H N twin
  constructor
  · intro z s c c' x x' Φ Ρ Ψ Ω fixed fixed' z' star
    obtain ⟨m,pm⟩ := hr_pair_total w twin.1 Φ Ψ
    obtain ⟨l,r,cl,xr,bal⟩ := hr_mixed w twin.1 head twin.2.2.1
      (am_star_axis w (am_star_rev w star)) star fixed fixed' pm
    exact ⟨m,l,r,pm,cl,xr,bal⟩
  intro d z dd
  have rz := am_closed w dd (ad_axis w dd)
  have path := hk_at copy.1 d
  have nq := (string_mark w hi path).2
  have fit := copy.2.2.2.2.2.1 d z dd
  obtain ⟨u,a,v,g,col,rep⟩ := columns_of_string w hi k' l' dd path
  have test := fun {x Φ Ρ} (fixed : HRFixed Q e o I F ι A z q o x Φ Ρ) =>
    hr_columns w hi k' l' dd path fit ready.1 col rep fixed
  constructor
  · intro x Φ Ρ fixed
    obtain ⟨diag,xv⟩ := test fixed
    have nv := weak_midpoint_live w hi k' l' rz col diag
    exact hr_change w ready drive twin nq rz fixed
      (fun xo => nv (am_trans (am_rev xv) xo))
  intro x x' Φ Ρ Ψ Ω m t n s fixed fixed' one two
  have xx := am_trans (test fixed).2 (am_rev (test fixed').2)
  exact ⟨xx,hr_same w head twin nq xx fixed fixed' one two⟩

#print axioms HRLaw
#print axioms hr_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
