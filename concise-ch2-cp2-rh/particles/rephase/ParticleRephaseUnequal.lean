import ParticleRephaseEndpoints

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

/-- Apply the two distinct critical phases to the same live
    coefficient. Both operational tests can hold while the
    original, unmodified exchange fails. -/
theorem particle_rephase_unequal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (test : ∀ H', 𝒮 H' ↔ PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
      IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e)
    (ef : T' e f) (phases : SixthPair Q e o a b)
    (good : ∃ u n, am_star Q e o c u ∧ IntrinsicSum Q c u o ∧
      am_mul Q e o c u n ∧ am_mul Q e o r n e) :
    ∃ H' i k, 𝒮 H' ∧ H' e i ∧ H' f k ∧ ¬ SameRow Q i k ∧ ¬ SectionMove T' H' H' := by
  have copy := good
  obtain ⟨u,p,cu,_,cp,rp⟩ := copy
  have live : ¬ SameRow Q c o :=
    fun co => am_one_live w ((am_zero w rp).mpr (.inr ((am_zero w cp).mpr (.inl co))))
  obtain ⟨ab,_,_,apart,_⟩ := particle_factor_six w phases
  have ba := am_reverse w phases.2.2
  obtain ⟨i,ac,_⟩ := am_total w (ad_axis w phases.2.2) c
  obtain ⟨k,bc,_⟩ := am_total w (ad_axis w ba) c
  have diff : ¬ SameRow Q i k :=
    fun eq => apart (particle_action_cancel w live (am_move w ac am_refl am_refl eq) bc)
  have ri := am_closed w ac (am_star_axis w cu)
  have rk := am_closed w bc (am_star_axis w cu)
  obtain ⟨H',span,power,fit⟩ := (particle_block_realize w kc two three).2.1 i e k ri am_unit rk
  have ph : PowerSpace Q e o K r H' := ⟨span,power⟩
  obtain ⟨ei,fk⟩ := particle_tripod_ends w kc ph fit
  have mh := (mixed H' i e k ph ri am_unit rk fit e).mpr am_refl
  obtain ⟨v,h,iv,vk,prod,rh⟩ := particle_rephase_endpoints w (am_star_rev w ab) ba
    (particle_reassociate w ba ac am_one_left)
    (particle_reassociate w phases.2.2 bc am_one_left) good
  exact ⟨H',i,k,(test H').mpr ⟨ph,mh,i,k,v,h,ei,fk,iv,vk,prod,rh⟩,ei,fk,diff,
    fun move => diff (particle_section_single w kc two three ph.1 ((move ef i).mp ei) fk)⟩

#print axioms particle_rephase_unequal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
