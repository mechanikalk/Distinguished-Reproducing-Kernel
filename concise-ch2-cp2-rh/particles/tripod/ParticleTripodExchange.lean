import ParticleTripodPoint

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Frame exchange forces equality of the endpoint coefficients.
    The cycle measurement fixes the mixed coefficient. -/
theorem particle_tripod_form (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ef : T' e f) (ph : PowerSpace Q e o K r H')
    (unit : CyclicMean Q e o t x y z H' e) (fixed : SectionMove T' H' H') :
    ∃ c, Aligned Q e c ∧ PlaneFit Q e o H' (BlockTwo Q e o f) c e c o := by
  obtain ⟨i,j,k,ri,rj,rk,fit⟩ := (particle_block_complete w kc two three ph.1).2.2.1 ph.2
  obtain ⟨he,hf⟩ := particle_tripod_ends w kc ph fit
  have ki := particle_section_single w kc two three ph.1 hf ((fixed ef i).mp he)
  have ej := (mixed H' i j k ph ri rj rk fit e).mp unit
  refine ⟨i,ri,?_⟩
  intro u a b c d block
  obtain ⟨_,hit,blend⟩ := fit u a b c d block
  exact ⟨_,hit,particle_blend_move w blend ⟨am_refl,am_rev ej,ki,am_refl⟩⟩

/-- Conversely the symmetric coefficients give equality at every
    exchanged point, including points with zero readings. -/
theorem particle_tripod_exchange (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (swap : ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b))
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o) :
    SectionMove T' H' H' := by
  intro u v uv z
  obtain ⟨a,b,i,j,k,ua,ub,aa,ab,bb,block⟩ := particle_tripod_point w u
  have vb := (first v b).mp ((swap u v uv b).2.mp ((second u b).mpr ub))
  have va := (second v a).mp ((swap u v uv a).1.mp ((first u a).mpr ua))
  have other := particle_tripod_block w vb va bb (aq_comm w ab ub.1) aa
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,ik⟩ := add i k
  obtain ⟨q,cp,_⟩ := am_total w rc p
  obtain ⟨_,sum⟩ := add q j
  have hu := particle_tripod_read w kc ph rc fit block ik cp sum
  have hv := particle_tripod_read w kc ph rc fit other (an_swap w ik) cp sum
  exact ⟨fun uz => particle_section_rows w kc ph.1 hv
      (particle_section_single w kc two three ph.1 hu uz),
    fun vz => particle_section_rows w kc ph.1 hu
      (particle_section_single w kc two three ph.1 hv vz)⟩

#print axioms particle_tripod_form
#print axioms particle_tripod_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
