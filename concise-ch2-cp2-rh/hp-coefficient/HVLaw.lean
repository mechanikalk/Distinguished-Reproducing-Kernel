import HVRealize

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

variable {U V H G Y Z J R₀ R₁ : X}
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

variable {χ θ : α → X} {ν : α}
variable {l w' d' z' s' v' c' y' j' r' t' x' h' q' u' a' b' g' m' n' k'₀ : X}

variable {C₀ : X → X → X → X → X → X → X → X → X → X → Prop}
variable {J₀ : ((X → X → X) × α × α) → Prop}
variable {H₀ : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}

variable {Φ Ρ Ψ Ω Δ Λ Ξ Γ : ((X → X → X) × α × α) → X}

/-- Forgetting the change on this specific order recovers precisely
    the earlier boundary reading on its particular graph. -/
theorem hv_match (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (seq : HVSequence Q e o i q C₀) (copy : HVCopy Q e o K L i q C₀ W I F ι A B)
    (law : HRLaw Q e o K L i q W I F ι A) (dd : am_mul Q e o d d z) :
    (∃ t, HVAt Q C₀ z z c t) ↔ HQRead Q e o (HQTrial Q e o K L d I F A) q c := by
  have rz := am_closed w dd (ad_axis w dd)
  have read : ∀ {b t}, HVAt Q C₀ z z b t → HQRead Q e o (HQTrial Q e o K L d I F A) q b := by
    intro b t val
    obtain ⟨x,Φ,Ρ,pair⟩ := hv_realize (ι:=ι) w hi seq copy rz val
    exact (law.2.1 d z dd b).mpr ⟨x,Φ,Ρ,pair.1⟩
  constructor
  · rintro ⟨_,val⟩
    exact read val
  intro hit
  obtain ⟨b,t,val⟩ := hv_values w seq rz rz
  obtain ⟨_,_,eq⟩ := (law.1.1 d z dd).2.1
  have cb := am_trans ((eq c).mp hit) (am_rev ((eq b).mp (read val)))
  exact ⟨t,(hv_unique w seq val).mpr ⟨cb,am_refl⟩⟩

def HVLaw (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i q : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop)
    (W : X → X → X → (X → X → X → Prop) → Prop)
    {α : Type} (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A : X → X → (α → X) → (α → X) → Prop) : Prop :=
  HRLaw Q e o K L i q W I F ι A ∧
  (∀ z, Aligned Q e z → ∀ c t, HVAt Q C z z c t →
    ∃ x Φ Ρ, HVReturnPair Q e o I F ι A z q c t x Φ Ρ) ∧
  (∀ d z, am_mul Q e o d d z → ∀ c,
    (∃ t, HVAt Q C z z c t) ↔ HQRead Q e o (HQTrial Q e o K L d I F A) q c) ∧
  ∀ J H N, HQTwin Q e o I F ι A J H N →
    (∀ z u h v g U L V G c t, am_star Q e o z z → C z z u h v g U L V G →
      IntrinsicSum Q u g c → IntrinsicSum Q U G t →
      ∃ x Φ Ρ m l r, HVReturnPair Q e o I F ι A z q c t x Φ Ρ ∧ SameRow Q x v ∧
        HRPair Q e o H Φ Φ m ∧ ro_positive Q e o m ∧ ap_value Q e o t v l ∧
        ap_value Q e o V c r ∧ IntrinsicSum Q r m l) ∧
    (∀ z, Aligned Q e z → ∀ t, HVAt Q C z z o t →
      ∃ x Φ Ρ m, HVReturnPair Q e o I F ι A z q o t x Φ Ρ ∧
        HRSlope Q e o I F ι A H z x Φ m t) ∧
    (∀ d z, am_mul Q e o d d z → ∀ t, HVAt Q C z z o t →
      ∀ x Φ Ρ, HRFixed Q e o I F ι A z q o x Φ Ρ →
        ∃ m, HRSlope Q e o I F ι A H z x Φ m t) ∧
    ∀ h d z, Aligned Q e h → am_mul Q e o i h d → am_mul Q e o d d z →
      ((∃ t, HVAt Q C z z o t) ↔
        ∃ U V, HMEigen Q e o H (HKJoin ι ι A A o o)
          (HMCore Q e o H (HKJoin ι ι A A o o) N) h U V)

theorem hv_law (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (seq : HVSequence Q e o i q C₀) (copy : HVCopy Q e o K L i q C₀ W I F ι A B) :
    HVLaw Q e o K L i q C₀ W I F ι A := by
  have law := hr_law w hi k' l' copy.1 copy.2.1
  refine ⟨law,fun _ rz _ _ => hv_realize w hi seq copy rz,
    fun _ _ dd _ => hv_match w hi seq copy law dd,?_⟩
  intro J H N twin
  have answer : ∀ z, Aligned Q e z → ∀ t, HVAt Q C₀ z z o t →
      ∃ x Φ Ρ m, HVReturnPair Q e o I F ι A z q o t x Φ Ρ ∧
        HRSlope Q e o I F ι A H z x Φ m t := by
    intro z rz t val
    obtain ⟨x,Φ,Ρ,pair⟩ := hv_realize (ι:=ι) w hi seq copy rz val
    have nq := (string_mark w hi (hk_at copy.1.1 o)).2
    obtain ⟨m,slope⟩ := hv_slope w copy.1.2.1 copy.2.1 twin nq rz pair
    exact ⟨x,Φ,Ρ,m,pair,slope⟩
  refine ⟨?_,answer,?_,?_⟩
  · intro z u h v g U H₁ V G c t star path ug UG
    exact hv_mass w hi copy.1.2.1 twin star (hv_diagonal seq path)
      (copy.2.2 z (am_star_axis w star) _ _ _ _ _ _ _ _ path) ug UG
  · intro d z dd t val x Φ Ρ fixed
    obtain ⟨y,Ψ,Ω,n,pair,sol⟩ := answer z (am_closed w dd (ad_axis w dd)) t val
    obtain ⟨all,same⟩ := (law.2.2 J H N twin).2 d z dd
    obtain ⟨_,m,s,other⟩ := all x Φ Ρ fixed
    obtain ⟨_,_,st⟩ := same x y Φ Ρ Ψ Ω m s n t fixed pair.1 other sol
    obtain ⟨star,nx,mass,pm,_,ns,sx,_,blank,eq⟩ := other
    have act := (eq t).mpr (am_rev st)
    obtain ⟨_,_,_,_,_,run,_⟩ := id act
    refine ⟨m,star,nx,mass,pm,(hr_aligned w run).1,fun to' => ns (am_trans st to'),
      ap_compat w sx st am_refl am_refl,act,blank,?_⟩
    intro r
    exact ⟨fun a => am_trans ((eq r).mp a) st,fun rt => (eq r).mpr (am_trans rt (am_rev st))⟩
  intro h d z rh ih dd
  exact (hv_match w hi seq copy law dd).trans ((law.1.2.2 J H N twin).2.2 h d rh ih)

#print axioms hv_match
#print axioms HVLaw
#print axioms hv_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
