import ParticleRephaseBalance
import ParticleRephaseMotion
import ParticleRephaseFit
import ParticleRephaseProduct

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

/-- Read arbitrary endpoints while the cyclic mean fixes the
    mixed coefficient. The two pure coefficients remain independent. -/
theorem particle_rephase_form (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ph : PowerSpace Q e o K r H') (unit : CyclicMean Q e o t x y z H' e) :
    ∃ i k, Aligned Q e i ∧ Aligned Q e k ∧ PlaneFit Q e o H' (BlockTwo Q e o f) i e k o := by
  obtain ⟨i,j,k,ri,rj,rk,fit⟩ := (particle_block_complete w kc two three ph.1).2.2.1 ph.2
  have ej := (mixed H' i j k ph ri rj rk fit e).mp unit
  refine ⟨i,k,ri,rk,?_⟩
  intro u A B C D block
  obtain ⟨_,hit,blend⟩ := fit u A B C D block
  exact ⟨_,hit,particle_blend_move w blend ⟨am_refl,am_rev ej,am_refl,am_refl⟩⟩

/-- A rescaled action balances the two endpoint norms. Take the
    change of phases furnished by that equality. It leaves the mean
    and composition test intact and recovers exchange in this frame. -/
theorem particle_rephase_align (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kr : TableAction K R')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (swap : ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b))
    (select : ∀ H', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
      SectionMove T' H' H' → (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) →
      CyclicAxis Q e o r t K x y z R' T' H')
    (ph : PowerSpace Q e o K r H') (unit : CyclicMean Q e o t x y z H' e)
    (test : (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
    (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))) :
    ∃ A' m n i k c, CyclicAxis Q e o r t K x y z R' T' A' ∧ A' e c ∧
      H' e i ∧ H' f k ∧ am_star Q e o m n ∧ am_mul Q e o m n e ∧
      am_mul Q e o m i c ∧ am_mul Q e o n k c := by
  obtain ⟨i,k,ri,rk,fit⟩ := particle_rephase_form w kc two three mixed ph unit
  obtain ⟨ei,fk⟩ := particle_tripod_ends w kc ph fit
  obtain ⟨_,ip,kp⟩ := particle_rephase_balance w kc lp two three neg ph ei fk test.2
  obtain ⟨m,n,c,mn,prod,mi,nk⟩ := particle_rephase_half w ip kp
  obtain ⟨u,v,U',_,uv,uu,vv,ku,lu,fu,gu⟩ := particle_rephase_motion w kc lp two three pair mn prod
  obtain ⟨A',pa,move⟩ := particle_space_pull (particle_power_space w kc lp r) ku lu ph
  have ah : SectionMove U' A' H' := fun {_ _} xy z => move _ _ z xy
  have adjusted := particle_rephase_fit w first second ku uv fu gu uu vv mi nk fit ah
  have rc := am_closed w mi ri
  have one := (mixed A' c e c pa rc am_unit rc adjusted e).mpr am_refl
  have fixed : SectionMove T' A' A' := particle_tripod_exchange w kc two three first second swap pa rc adjusted
  have closed := particle_rephase_product w kc lp pair first second kr fr gr ku lu uv fu gu ph ah test.1
  exact ⟨A',m,n,i,k,c,select A' pa one fixed closed,(particle_tripod_ends w kc pa adjusted).1,
    ei,fk,mn,prod,mi,nk⟩

#print axioms particle_rephase_form
#print axioms particle_rephase_align
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
