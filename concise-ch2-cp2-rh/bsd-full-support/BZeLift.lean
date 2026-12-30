import BZeRestore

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

/-- Restore p at every support and keep the multiplier independent of that support. -/
theorem bze_add (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hd : rc_count Q e o d) (hb : rc_count Q e o b)
    (hp : CountPrime Q e o p) (hv : rc_count Q e o v) (pv : am_mul Q e o p v r)
    (restore : BZeRestore Q e o j s p G) (cost : BZeCost Q e o j s d b r G) :
    ∃ B, rc_count Q e o B ∧ BZeCost Q e o j s d B v G := by
  obtain ⟨l,hl,add⟩ := restore
  obtain ⟨L,lL,hL⟩ := bmo_pow w hl hd
  obtain ⟨a,ha,Lb⟩ := cd_mul w hL hb
  obtain ⟨B,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  have hB := count_add w ha hb ab
  refine ⟨B,hB,?_⟩
  intro t ht nt old
  obtain ⟨N,_,Bt⟩ := cd_mul w hB ht
  rcases cd_decide w hp.1 ht with hit|miss
  · obtain ⟨u,hu,nu,ut,clear,agree⟩ := bze_strip w data hp hv pv ht nt old
    obtain ⟨c,z,m,hc,cz,bu,zm,band⟩ := cost u hu nu clear
    obtain ⟨y,hy,lc⟩ := cd_mul w hl hc
    obtain ⟨q,_,Lz⟩ := cd_mul w hL (bmo_count w hc cz)
    obtain ⟨T,_,Lm⟩ := cd_mul w hL (count_mul w hb hu bu)
    exact ⟨y,q,N,hy,(rpow_product w lc lL cz).mpr Lz,Bt,
      within_trans w (be_mono w hL zm Lz Lm)
        (bmo_mul w ha ht ⟨b,hb,ab⟩ ut (am_compose w Lb bu Lm) Bt),
      add t ht hit c y hc lc (bzc_move w (bfs_keep w data (bfs_inside w hu)) agree band)⟩
  obtain ⟨c,z,m,hc,cz,bt,zm,band⟩ :=
    cost t ht nt ((bsp_avoid_more w hp hv pv t).mpr ⟨old,miss⟩)
  exact ⟨c,z,N,hc,cz,Bt,within_trans w zm
    (be_mono w ht ⟨a,ha,an_swap w ab⟩ (aq_comm w bt (cd_axis w ht))
      (aq_comm w Bt (cd_axis w ht))),band⟩

theorem bze_lift (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hd : rc_count Q e o d)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (restore : ∀ p, CountPrime Q e o p → BZeRestore Q e o j s p G)
    (hb : rc_count Q e o b) (cost : BZeCost Q e o j s d b r G) :
    ∃ B, rc_count Q e o B ∧ BZeCost Q e o j s d B e G := by
  refine count_prime_induction w hr nr (fun x =>
    ∀ a, rc_count Q e o a → BZeCost Q e o j s d a x G →
      ∃ B, rc_count Q e o B ∧ BZeCost Q e o j s d B e G) ?_ ?_ b hb cost
  · intro x xe a ha bound
    exact ⟨a,ha,fun t ht nt _ => bound t ht nt (fun p hp pt px =>
      bsp_avoid_unit w t p hp pt (cd_move w px am_refl xe))⟩
  intro p x y hp hx _ ih px a ha bound
  obtain ⟨B,hB,paid⟩ := bze_add w data hd ha hp hx px (restore p hp) bound
  exact ih B hB paid

#print axioms bze_add
#print axioms bze_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
