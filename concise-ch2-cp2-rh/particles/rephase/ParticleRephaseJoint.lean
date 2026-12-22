import ParticleRephaseCompare
import ParticleRephaseGraph
import ParticleRephaseUnequal
import ParticleRephaseCycle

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

/-- No exchange requirement occurs in the comparison. Its image
    is a single orbit of diagonal changes of phase. Each first
    endpoint in the measured shell occurs and determines the whole
    graph. The same critical gap governs exact composition. -/
theorem particle_rephase_joint (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (phases : SixthPair Q e o a b)
    (gap : IntrinsicSum Q b Z a) (norm : NormAt Q e o Z t)
    (td : am_mul Q e o t d e) (dp : IntrinsicSum Q d p e) (dl : IntrinsicSum Q d l o)
    (np : ¬ SameRow Q p o)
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
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')) ) :
    let passes := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))))
    let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
    let mix := fun (s : X) (H' : X → X → Prop) =>
      (∀ u v, maps s H' e u → maps s H' f v →
        F' u s ∧ ∃ i j k, G' u i ∧ F' v j ∧ G' v k ∧ IntrinsicSum Q s k o ∧
          am_star Q e o s k ∧ am_mul Q e o k k l ∧
          NormAt Q e o k d ∧ NormAt Q e o i p ∧ NormAt Q e o j p) ∧
      (¬ ∃ a, MotionGain Q e o (maps s H') F' a) ∧
      (¬ ∃ b, MotionGain Q e o (maps s H') G' b)
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    (∀ H' I' J', CyclicAxis Q e o r t K x y z R' T' H' →
      PowerSpace Q e o K r I' → PowerSpace Q e o K r J' →
      SectionMove R' I' H' → SectionMove R' J' I' → SectionMove R' H' J' →
      ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
      ∀ u, Aligned Q e u → ¬ SameRow Q u o →
        (returns u H' I' J' ↔ SameRow Q u s) ∧
        (returns u I' J' H' ↔ SameRow Q u s) ∧
        (returns u J' H' I' ↔ SameRow Q u s)) →
    (∀ H', passes H' ↔ PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
      IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e) ∧
    (∀ i, (∃ n, NormAt Q e o i n ∧ am_mul Q e o r n e) ↔
      ∃ H', passes H' ∧ H' e i ∧ ∀ I', passes I' → I' e i → Equivalent H' I') ∧
    (∃ H' i k, passes H' ∧ H' e i ∧ H' f k ∧ ¬ SameRow Q i k ∧ ¬ SectionMove T' H' H') ∧
    (∀ H' C', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
      CyclicAxis Q e o r t K x y z R' T' C' →
      (passes H' ↔ ∃ a b U', am_star Q e o a b ∧ am_mul Q e o a b e ∧
      TableAction K U' ∧ TableAction L U' ∧ MotionGain Q e o U' F' a ∧
      MotionGain Q e o U' G' b ∧ SectionMove U' H' C')) ∧
    (∀ H', passes H' →
      ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
        TableAction K (maps s H') ∧ TableAction L (maps s H') ∧
        am_mul Q e o s s l ∧ NormAt Q e o s d ∧ mix s H' ∧
        ∀ I' J', PowerSpace Q e o K r I' → PowerSpace Q e o K r J' →
      SectionMove R' I' H' → SectionMove R' J' I' → SectionMove R' H' J' →
          ∀ u, Aligned Q e u → ¬ SameRow Q u o →
            (returns u H' I' J' ↔ SameRow Q u s) ∧
            (returns u I' J' H' ↔ SameRow Q u s) ∧
            (returns u J' H' I' ↔ SameRow Q u s)) := by
  intro passes maps mix returns old
  have compare : ∀ {H'}, PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
      ((((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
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
      TableAction L (AreaOutput Q e o f (SectionScale Q e o s H')))) :=
    fun {_} ph unit => particle_rephase_compare w kc lp two three neg pair first second kr fr gr
      mixed ef swap base select roots ph unit
  have test : ∀ H', passes H' ↔ PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
      IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e := by
    intro H'
    exact ⟨fun h => ⟨h.1,h.2.1,(compare h.1 h.2.1).1.mp h.2.2⟩,
      fun h => ⟨h.1,h.2.1,(compare h.1 h.2.1).1.mpr h.2.2⟩⟩
  obtain ⟨A',axis⟩ := base
  obtain ⟨c,ec⟩ := (particle_span w kc two three axis.1.1 e).1
  have good := (roots A' axis).1 c ec
  refine ⟨test,particle_rephase_graph w kc two three mixed test,
    particle_rephase_unequal w kc two three mixed test ef phases good,?_,?_⟩
  · intro H' C' ph unit chosen
    have iff := (compare ph unit).2.1 C' chosen
    exact ⟨fun h => iff.mp h.2.2,fun move => ⟨ph,unit,iff.mpr move⟩⟩
  intro H' hit
  obtain ⟨ph,unit,checked⟩ := hit
  have cmp := compare ph unit
  obtain ⟨s,rs,ns,sz,ku,lu⟩ := cmp.2.2 checked
  have ss := particle_turns_signed w phases gap norm sz td dl
  have sd := particle_turns_norm w norm sz td
  have ps := (particle_power_space w kc lp r).2.1.1 s _ rs ph
  refine ⟨s,rs,ns,sz,ku,lu,ss,sd,particle_turns_mix w kc lp two three neg first second mixed
    ph unit rs ps sd dp ns dl ss np ku,?_⟩
  intro I' J' pi pj ih ji hj u ru nu
  have orbit := (cmp.2.1 A' axis).mp checked
  obtain ⟨v,_,_,vz,only⟩ := particle_rephase_cycle w kc lp pair first second kr fr gr
    ph pi pj ih ji hj axis orbit old
  have live : ¬ SameRow Q Z o := fun h => am_one_live w ((am_zero w sz).mpr (.inr h))
  have vs := particle_action_cancel w live vz sz
  have eq : SameRow Q u v ↔ SameRow Q u s :=
    ⟨fun h => am_trans h vs,fun h => am_trans h (am_rev vs)⟩
  obtain ⟨a,b,c⟩ := only u ru nu
  exact ⟨a.trans eq,b.trans eq,c.trans eq⟩

#print axioms particle_rephase_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
