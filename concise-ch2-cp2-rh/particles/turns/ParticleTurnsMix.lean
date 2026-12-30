import ParticleTurnsEntry
import ParticleTurnsSigned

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

/-- A normalized turn sends each of the two linear probes to a
    point with the same two measured coordinate norms. Neither
    original linear reading can therefore have a scalar gain. -/
theorem particle_turns_mix (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ph : PowerSpace Q e o K r H') (unit : CyclicMean Q e o t x y z H' e)
    (rs : Aligned Q e s) (ps : PowerSpace Q e o K r (SectionScale Q e o s H'))
    (sd : NormAt Q e o s d) (dp : IntrinsicSum Q d p e)
    (ns : ¬ SameRow Q s o) (dl : IntrinsicSum Q d l o)
    (ss : am_mul Q e o s s l) (np : ¬ SameRow Q p o)
    (ck : TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))) :
    let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
    let mix := fun (s : X) (H' : X → X → Prop) =>
      (∀ u v, maps s H' e u → maps s H' f v →
        F' u s ∧ ∃ i j k, G' u i ∧ F' v j ∧ G' v k ∧ IntrinsicSum Q s k o ∧
          am_star Q e o s k ∧ am_mul Q e o k k l ∧
        NormAt Q e o k d ∧ NormAt Q e o i p ∧ NormAt Q e o j p) ∧
      (¬ ∃ a, MotionGain Q e o (maps s H') F' a) ∧
      (¬ ∃ b, MotionGain Q e o (maps s H') G' b)
    mix s H' := by
  intro maps mix
  have basis := particle_primitive_basis w
  have fe := ap_swap w basis.2.2.2 am_star_zero
  have swapped : PlaneFrame Q e o e f e := ⟨basis.1,basis.2.2.1,basis.2.1,fe⟩
  have read : ∀ u v, maps s H' e u → maps s H' f v →
      F' u s ∧ ∃ i j k, G' u i ∧ F' v j ∧ G' v k ∧ IntrinsicSum Q s k o ∧
        am_star Q e o s k ∧ am_mul Q e o k k l ∧
        NormAt Q e o k d ∧ NormAt Q e o i p ∧ NormAt Q e o j p := by
    intro u v eu fv
    have ue := particle_turns_entry w kc two three mixed ph unit rs ps eu
    have ve := particle_closure_polar w kc two three ps eu fv (wa_first w ue)
    obtain ⟨k,sk,_⟩ := (an_group w).inverse s
    have vk := wa_other w (wa_flip w ve sk)
    obtain ⟨i,ui,_⟩ := ap_total w u f
    obtain ⟨j,vj,_⟩ := ap_total w v e
    obtain ⟨l,kl⟩ := scalar_norm w vk.1
    have el := norm_mul w ⟨g,an_self w neg,sign_unit w neg⟩ sd (sign_mul w neg sk) kl
    have ld := am_congr w el am_one_left am_refl am_refl
    obtain ⟨b,kb,prod⟩ := kl
    have kd : NormAt Q e o k d := ⟨b,kb,am_move w prod am_refl am_refl ld⟩
    have uu := (hs_action_linear w kc lp ck).1 eu eu basis.2.1
    have vv := (hs_action_linear w kc lp ck).1 fv fv basis.2.2.1
    obtain ⟨star,kk⟩ := particle_turns_opposite w neg ns dl sd ss sk
    exact ⟨(first u s).mpr ue,i,j,k,(second u i).mpr ui,(first v j).mpr vj,(second v k).mpr vk,
      sk,star,kk,kd,particle_turns_complement w basis dp uu ue ui sd,
      particle_turns_complement w swapped dp vv vk vj kd⟩
  obtain ⟨u,eu⟩ := ck.total e
  obtain ⟨v,fv⟩ := ck.total f
  obtain ⟨_,i,j,k,ui,vj,_,_,_,_,_,ip,jp⟩ := read u v eu fv
  refine ⟨read,?_,?_⟩
  · rintro ⟨a,gain⟩
    have aj := gain f v o j fv ((first f o).mpr fe) vj
    exact np ((norm_zero w jp).mpr ((am_zero w aj).mpr (.inr am_refl)))
  rintro ⟨b,gain⟩
  have bi := gain e u o i eu ((second e o).mpr basis.2.2.2) ui
  exact np ((norm_zero w ip).mpr ((am_zero w bi).mpr (.inr am_refl)))

#print axioms particle_turns_mix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
