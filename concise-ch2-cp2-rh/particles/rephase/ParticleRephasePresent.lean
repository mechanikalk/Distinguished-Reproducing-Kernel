import ParticleRephaseAlign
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

/-- The two measurements at the frame points suffice to move from
    any selected symmetric seed to the entire original quadratic.
    The resulting comparison holds on all inputs. -/
theorem particle_rephase_present (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ef : T' e f)
    (roots : ∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
      (∀ c, H' e c → ∃ u n, am_star Q e o c u ∧ IntrinsicSum Q c u o ∧
      am_mul Q e o c u n ∧ am_mul Q e o r n e) ∧
      (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
      ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')) )
    (ph : PowerSpace Q e o K r H') (unit : CyclicMean Q e o t x y z H' e)
    (ends : ∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
      IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e) :
    ∀ C', CyclicAxis Q e o r t K x y z R' T' C' → ∃ a b U', am_star Q e o a b ∧ am_mul Q e o a b e ∧
      TableAction K U' ∧ TableAction L U' ∧ MotionGain Q e o U' F' a ∧
      MotionGain Q e o U' G' b ∧ SectionMove U' H' C' := by
  intro C' chosen
  obtain ⟨i,k,u,n,ei,fk,iu,uk,ip,rp⟩ := ends
  obtain ⟨c,rc,seed⟩ := particle_tripod_form w kc two three mixed ef chosen.1 chosen.2.1 chosen.2.2.1
  have ec := (particle_tripod_ends w kc chosen.1 seed).1
  obtain ⟨l,j,star,prod,lc,jc,_⟩ := particle_rephase_match w two ((roots C' chosen).1 c ec)
    (i:=i) (k:=k) ⟨u,n,iu,uk,ip,rp⟩
  obtain ⟨a,b,U',ab,one,aa,bb,ku,lu,fu,gu⟩ := particle_rephase_motion w kc lp two three pair star prod
  obtain ⟨A',pa,pull⟩ := particle_space_pull (particle_power_space w kc lp r) ku lu chosen.1
  have move : SectionMove U' A' C' := fun {_ _} xy z => pull _ _ z xy
  have other := particle_rephase_fit w first second ku one fu gu aa bb lc jc seed move
  obtain ⟨_,_,_,_,fit⟩ := particle_rephase_form w kc two three mixed ph unit
  obtain ⟨he,hf⟩ := particle_tripod_ends w kc ph fit
  have eq := particle_fit_same w kc two three _ (particle_block_two w two).1 ph.1 pa.1 fit other
    ⟨particle_section_single w kc two three ph.1 he ei,am_refl,
      particle_section_single w kc two three ph.1 hf fk,am_refl⟩
  exact ⟨a,b,U',ab,one,ku,lu,fu,gu,fun {x _} xy z => (eq x z).trans (move xy z)⟩

/-- A presentation by a symmetric seed gives closure and restores
    the very scale determined by the original critical gap. -/
theorem particle_rephase_from_seed (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kr : TableAction K R')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (roots : ∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
      (∀ c, H' e c → ∃ u n, am_star Q e o c u ∧ IntrinsicSum Q c u o ∧
      am_mul Q e o c u n ∧ am_mul Q e o r n e) ∧
      (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
      ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')) )
    (ph : PowerSpace Q e o K r H')
    (chosen : CyclicAxis Q e o r t K x y z R' T' C')
    (orbit : ∃ a b U', am_star Q e o a b ∧ am_mul Q e o a b e ∧
      TableAction K U' ∧ TableAction L U' ∧ MotionGain Q e o U' F' a ∧
      MotionGain Q e o U' G' b ∧ SectionMove U' H' C') :
    (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
    ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')) ∧
      TableAction L (AreaOutput Q e o f (SectionScale Q e o s H')) := by
  obtain ⟨c,d,U',_,cd,ku,lu,fu,gu,hc⟩ := orbit
  obtain ⟨_,closed,s,rs,ns,sz,ck⟩ := roots C' chosen
  have area : ∀ x y u v d, U' x u → U' y v → wa Q e f o x y d → wa Q e f o u v d :=
    fun _ _ _ _ _ => particle_closure_area w first second fu gu cd
  exact ⟨particle_rephase_product w kc lp pair first second kr fr gr ku lu cd fu gu chosen.1 hc closed,
    s,rs,ns,sz,particle_rephase_action w kc lp two three ku area ph hc rs ck⟩

#print axioms particle_rephase_present
#print axioms particle_rephase_from_seed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
