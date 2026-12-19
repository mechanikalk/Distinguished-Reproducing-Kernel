import HNFamily
import HNMeasured
import HNTotal
import HNColumns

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

variable {α β : Type} {I : α → Prop} {J : β → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {κ : β} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}


variable {U V Y Z N O B₀ B₁ C₀ C₁ : (X × (α → X)) × (X × (α → X))}
variable {ν : α}

variable {γ : Type} {Λ : γ → Prop} {δ : γ → γ}
variable {U₀ V₀ Y₀ Z₀ P₀ R₀ T₀ S₀ U₁ V₁ Y₁ Z₁ P₁ R₁ T₁ S₁ U₂ V₂ Y₂ Z₂ : γ → X → Prop}
variable {L₀ L₁ : (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → Prop}
variable {𝒞 : (γ → X → Prop) → Prop}

/-- The discrepancy of every pair of observers against a scalar
    trial is an initial reading returning to a blank position. If
    the trial is a mode, its discrepancy is geometric as well. -/
theorem hn_recover (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i)
    (built : HNBuilt Q e o K L i q W I F ι ν A N)
    (dd : am_mul Q e o d d z) (hh : am_mul Q e o h h a) (az : IntrinsicSum Q a z o)
    (mode : JoinedMode Q e o (W d)) (axis : HKAxis Q e I φ)
    (trial : HPMode Q e o K L d I F (A o o) φ ρ) :
    ∃ k, HNFirst Q e o F (A o o) N φ ∧
      HMEigen Q e o F (A o o) (HMCore Q e o F (A o o) N)
        h ((e,φ),(k,ρ)) ((h,φ),(e,ρ)) := by
  obtain ⟨fam,_,_,seed,R,order,law,positions⟩ := built
  have idx := fam.1.1
  have total := hk_total w fam.1
  have step := hn_step w idx total seed.1
  obtain ⟨k,ev⟩ := ht_lift w k' l' idx dd hh az trial
  have closed := hn_end_closed w step law
  have last := hn_total w idx (fun _ h => h) axis closed positions
  have wave := hn_measured_wave w idx total seed.1 trial.1 ev hh az
  have zero := hn_exclude w k' l' hi step order dd mode wave last
  have first := hn_first_zero w idx zero
  exact ⟨k,first,hn_lift w idx total seed.1 trial.1 ev first⟩

/-- A trace zero on this order supplies an eigenstate on the actual
    determined family of every such realization. -/
theorem hn_mode (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i)
    (built : HNBuilt Q e o K L i q W I F ι ν A N) (rh : Aligned Q e h) (ih : am_mul Q e o i h d) :
    (∃ U V, HMEigen Q e o F (A o o) (HMCore Q e o F (A o o) N) h U V) ↔
      JoinedMode Q e o (W d) := by
  obtain ⟨fam,needle,keep,seed,_⟩ := id built
  constructor
  · rintro ⟨U,V,ev⟩
    exact (hk_exact w k' l' fam hi ih rh).mp ⟨U,V,hm_visible w fam.1 needle keep seed ev⟩
  intro mode
  obtain ⟨a,hh,_⟩ := am_total w rh h
  obtain ⟨z,az,_⟩ := (an_group w).inverse a
  obtain ⟨_,em,ii⟩ := id hi
  have dd := aq_quad w ii hh ih ih (sign_mul w em az)
  obtain ⟨φ,ρ,axis,_,trial⟩ :=
    (hk_mode w k' l' fam.1.1 fam.2.1 dd (fam.2.2.2 d z dd)).mp mode
  obtain ⟨_,_,ev⟩ := hn_recover w k' l' hi built dd hh az mode axis trial
  exact ⟨_,_,ev⟩

#print axioms hn_recover
#print axioms hn_mode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
