import ParticleTripodSelect
import ParticleTripodPhase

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

/-- Both roots occur as endpoint measurements on actual sections.
    Every solution is equivalent to exactly one of the two. -/
theorem particle_tripod_classify (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (select : ∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔
      PowerSpace Q e o K r H' ∧ ∃ c, PlaneFit Q e o H' (BlockTwo Q e o f) c e c o ∧
        ∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o ∧
          ∃ h, am_mul Q e o c C h ∧ am_mul Q e o r h e) :
    ∃ a b U' V', am_star Q e o a b ∧ IntrinsicSum Q a b o ∧
      ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧ ¬ SameRow Q a b ∧
      CyclicAxis Q e o r t K x y z R' T' U' ∧ CyclicAxis Q e o r t K x y z R' T' V' ∧
      PlaneFit Q e o U' (BlockTwo Q e o f) a e a o ∧
      PlaneFit Q e o V' (BlockTwo Q e o f) b e b o ∧
      U' e a ∧ U' f a ∧ V' e b ∧ V' f b ∧ ¬ Equivalent U' V' ∧
      (∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔ Equivalent U' H' ∨ Equivalent V' H') := by
  obtain ⟨a,b,star,opp,na,nb,diff,roots⟩ := particle_tripod_phase w two neg
  have ra := am_star_axis w star
  have rb := am_star_axis w (am_star_rev w star)
  have make := (particle_block_realize w kc two three).2.1
  obtain ⟨U',su,pu,fu⟩ := make a e a ra am_unit ra
  obtain ⟨V',sv,pv,fv⟩ := make b e b rb am_unit rb
  have hu : PowerSpace Q e o K r U' := ⟨su,pu⟩
  have hv : PowerSpace Q e o K r V' := ⟨sv,pv⟩
  obtain ⟨ue,uf⟩ := particle_tripod_ends w kc hu fu
  obtain ⟨ve,vf⟩ := particle_tripod_ends w kc hv fv
  have first := (select U').mpr ⟨hu,a,fu,(roots a).mpr (.inl am_refl)⟩
  have second := (select V').mpr ⟨hv,b,fv,(roots b).mpr (.inr am_refl)⟩
  refine ⟨a,b,U',V',star,opp,na,nb,diff,first,second,fu,fv,ue,uf,ve,vf,
    fun eq => diff (particle_section_single w kc two three sv ((eq e a).mp ue) ve),?_⟩
  intro H'
  constructor
  · intro chosen
    obtain ⟨ph,c,fit,good⟩ := (select H').mp chosen
    rcases (roots c).mp good with ca|cb
    · exact .inl (particle_fit_same w kc two three _ (particle_block_two w two).1 su ph.1 fu fit
        ⟨am_rev ca,am_refl,am_rev ca,am_refl⟩)
    exact .inr (particle_fit_same w kc two three _ (particle_block_two w two).1 sv ph.1 fv fit
      ⟨am_rev cb,am_refl,am_rev cb,am_refl⟩)
  have lift : ∀ J', CyclicAxis Q e o r t K x y z R' T' J' → Equivalent J' H' → CyclicAxis Q e o r t K x y z R' T' H' := by
    intro J' chosen eq
    obtain ⟨pj,c,fit,good⟩ := (select J').mp chosen
    refine (select H').mpr ⟨(particle_power_space w kc lp r).2.2.1 _ _ pj eq,c,?_,good⟩
    intro u i j k l block
    obtain ⟨d,hit,read⟩ := fit u i j k l block
    exact ⟨d,(eq u d).mp hit,read⟩
  exact fun test => test.elim (lift U' first) (lift V' second)

#print axioms particle_tripod_classify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
