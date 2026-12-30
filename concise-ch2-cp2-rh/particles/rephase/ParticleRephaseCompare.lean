import ParticleRephasePresent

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

/-- A single test at the two endpoints, a representation by any
    selected exchange graph, and the two operational comparisons
    all agree. The latter ask for no particular scale or product. -/
theorem particle_rephase_compare (w : rw_marked Q e o f M D₀ P)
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
    (ef : T' e f) (swap : ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b))
    (base : ∃ C', CyclicAxis Q e o r t K x y z R' T' C')
    (select : ∀ H', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
      SectionMove T' H' H' → (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) →
      CyclicAxis Q e o r t K x y z R' T' H')
    (roots : ∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
      (∀ c, H' e c → ∃ u n, am_star Q e o c u ∧ IntrinsicSum Q c u o ∧
      am_mul Q e o c u n ∧ am_mul Q e o r n e) ∧
      (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
      ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')) )
    (ph : PowerSpace Q e o K r H') (unit : CyclicMean Q e o t x y z H' e) :
    (((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
    (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))) ↔ ∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
      IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e) ∧
    (∀ C', CyclicAxis Q e o r t K x y z R' T' C' →
      (((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
    (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))) ↔ ∃ a b U', am_star Q e o a b ∧ am_mul Q e o a b e ∧
      TableAction K U' ∧ TableAction L U' ∧ MotionGain Q e o U' F' a ∧
      MotionGain Q e o U' G' b ∧ SectionMove U' H' C')) ∧
    (((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
    (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))) → ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')) ∧
      TableAction L (AreaOutput Q e o f (SectionScale Q e o s H'))) := by
  have measure : ((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
    (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))) → ∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
      IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e := by
    intro test
    obtain ⟨A',m,n,i,k,c,axis,ec,ei,fk,mn,prod,mi,nk⟩ :=
      particle_rephase_align w kc lp two three neg pair first second kr fr gr mixed swap select ph unit test
    obtain ⟨u,h,iu,uk,ih,rh⟩ :=
      particle_rephase_endpoints w mn prod mi nk ((roots A' axis).1 c ec)
    exact ⟨i,k,u,h,ei,fk,iu,uk,ih,rh⟩
  have showAll : (∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
      IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e) → ∀ C', CyclicAxis Q e o r t K x y z R' T' C' → ∃ a b U', am_star Q e o a b ∧ am_mul Q e o a b e ∧
      TableAction K U' ∧ TableAction L U' ∧ MotionGain Q e o U' F' a ∧
      MotionGain Q e o U' G' b ∧ SectionMove U' H' C' :=
    particle_rephase_present w kc lp two three pair first second mixed ef roots ph unit
  have back (C' : X → X → Prop) (axis : CyclicAxis Q e o r t K x y z R' T' C')
      (move : ∃ a b U', am_star Q e o a b ∧ am_mul Q e o a b e ∧
      TableAction K U' ∧ TableAction L U' ∧ MotionGain Q e o U' F' a ∧
      MotionGain Q e o U' G' b ∧ SectionMove U' H' C') : ((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
    (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))) ∧ (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')) ∧
      TableAction L (AreaOutput Q e o f (SectionScale Q e o s H'))) := by
    obtain ⟨closed,s,rs,ns,sz,ck,cl⟩ :=
      particle_rephase_from_seed w kc lp two three pair first second kr fr gr roots ph axis move
    exact ⟨⟨closed,s,rs,ns,ck⟩,s,rs,ns,sz,ck,cl⟩
  obtain ⟨A',axis⟩ := base
  exact ⟨⟨measure,fun hit => (back A' axis (showAll hit A' axis)).1⟩,
    fun C' h => ⟨fun test => showAll (measure test) C' h,fun move => (back C' h move).1⟩,
    fun test => (back A' axis (showAll (measure test) A' axis)).2⟩

#print axioms particle_rephase_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
