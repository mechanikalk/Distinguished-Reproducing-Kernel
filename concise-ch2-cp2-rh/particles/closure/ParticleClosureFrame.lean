import ParticleClosureSelect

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

/-- Use the same frame for the three products, the two readings and the critical gap. -/
theorem particle_closure_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (phaseGap : IntrinsicSum Q b Z a) (norm : NormAt Q e o Z t) (tp : am_mul Q e o t p r) (tl : am_mul Q e o t l g)
    (rl : Aligned Q e l) (gap : IntrinsicSum Q e l p)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (td : am_mul Q e o t d e) (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (mn : IntrinsicSum Q m n g) (mm : am_mul Q e o m m n) (nn : am_mul Q e o n n m)
    (prod : am_mul Q e o m n e) (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n) :
    ∃ x y z F' G' A' B' R' S',
      PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
      (PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e) ∧
      (PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) ∧
      PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
      SplitMotion Q K B' R' ∧ SplitMotion Q K B' S' ∧ TableAction L R' ∧ TableAction L S' ∧
      (∀ T', SplitMotion Q K B' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
      R' x y ∧ S' x z ∧ (∀ u v, R' u v ↔ S' v u) ∧
      MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
      MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
      BlockTwo Q e o f x e e e o ∧ BlockTwo Q e o f y m e n o ∧ BlockTwo Q e o f z n e m o ∧
      (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
      (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
      (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
      (∃ Φ, ProductReading Q e o K L Φ ∧
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
        (∀ Φ, ProductReading Q e o K L Φ →
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
          (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
          (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) ∧
      (∀ H', PowerSpace Q e o K r H' →
        (Coupling Q e o t K (OuterReading Q e o F' H') ∧
          ∀ y, AxisWeight Q e o K L o (fun x z => OuterReading Q e o F' H' x y z)) ∧
        Equivalent (OuterReading Q e o F' H' x) H') ∧
      (∀ H', PowerSpace Q e o K r H' →
        (Coupling Q e o t K (OuterReading Q e o G' H') ∧
          ∀ y, AxisWeight Q e o K L e (fun x z => OuterReading Q e o G' H' x y z)) ∧
        Equivalent (OuterReading Q e o G' H' x) H') ∧
      (∀ H' I' d, PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
        ColumnPair Q e o K r H' H' d → ¬ SameRow Q d o →
        (¬ ∀ a, Equivalent (OuterReading Q e o F' H' a) (OuterReading Q e o G' I' a)) ∧
        (ColumnPair Q e o K r I' H' o →
          (¬ ∀ a, Equivalent (OuterReading Q e o F' H' a) (OuterReading Q e o F' I' a)) ∧
          (¬ ∀ a, Equivalent (OuterReading Q e o G' H' a) (OuterReading Q e o G' I' a)))) ∧
      let exchange := fun T' : X → X → Prop =>
        TableAction K T' ∧ TableAction L T' ∧ T' e f ∧ T' f e ∧
        ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b)
      (∃ T', exchange T') ∧ ∀ T', exchange T' →
        ((∀ H' a, PowerSpace Q e o K r H' → ∃ p, AreaOutput Q e o f H' a p ∧
            ∀ q, AreaOutput Q e o f H' a q → SameRow Q q p) ∧
          (∀ H', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
              ∃ I' J', PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
                SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J') ∧
          (let law := fun (H' I' J' : X → X → Prop) =>
               (∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) ∧
                 (∀ x y p u, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y p →
                   AreaOutput Q e o f J' x u → am_mul Q e o Z u p) ∧
                 (∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
                   AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o) ∧
                 PowerSpace Q e o K r (SectionScale Q e o Z J') ∧
                 ∀ D', PowerSpace Q e o K r D' →
                   ((∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
                     AreaOutput Q e o f D' x p) ↔
                     Equivalent D' (SectionScale Q e o Z J')) ∧
                   ((∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
                     AreaOutput Q e o f D' x p) →
                     ∀ c, CyclicMean Q e o t x y z D' c ↔ SameRow Q c Z)
           let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
             ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
               AreaOutput Q e o f (SectionScale Q e o d J') x p
           let turn := fun (d : X) (H' : X → X → Prop) =>
             PowerSpace Q e o K r (SectionScale Q e o d H') ∧
               (∀ a u s, AreaOutput Q e o f (SectionScale Q e o d H') a u → AreaOutput Q e o f (SectionScale Q e o d H') u s → IntrinsicSum Q a s o) ∧
               ∀ x y z u v, AreaOutput Q e o f (SectionScale Q e o d H') x y →
                 AreaOutput Q e o f (SectionScale Q e o d H') y z →
                 AreaOutput Q e o f (SectionScale Q e o d H') z u →
                 AreaOutput Q e o f (SectionScale Q e o d H') u v →
                 SameRow Q v x ∧ (SameRow Q z x ↔ SameRow Q x o)
           ∀ H' I' J', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
             SectionMove T' H' H' → PowerSpace Q e o K r I' → PowerSpace Q e o K r J' →
             SectionMove R' I' H' → SectionMove R' J' I' → SectionMove R' H' J' →
             (CyclicAxis Q e o r t K x y z R' T' H' ↔
               ∃ D', PowerSpace Q e o K r D' ∧
                 ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
                   AreaOutput Q e o f D' x p) ∧
             (CyclicAxis Q e o r t K x y z R' T' H' →
               law H' I' J' ∧ law I' J' H' ∧ law J' H' I' ∧
               ∃ d, Aligned Q e d ∧ ¬ SameRow Q d o ∧ am_mul Q e o d Z e ∧
                 turn d H' ∧ turn d I' ∧ turn d J' ∧
                 returns d H' I' J' ∧ returns d I' J' H' ∧ returns d J' H' I' ∧
                 ∀ c, Aligned Q e c → ¬ SameRow Q c o →
                   (returns c H' I' J' ↔ SameRow Q c d) ∧
                   (returns c I' J' H' ↔ SameRow Q c d) ∧ (returns c J' H' I' ↔ SameRow Q c d)))) ∧
        (∃ a b U' V', am_star Q e o a b ∧ IntrinsicSum Q a b o ∧
          ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧ ¬ SameRow Q a b ∧
          CyclicAxis Q e o r t K x y z R' T' U' ∧ CyclicAxis Q e o r t K x y z R' T' V' ∧
          PlaneFit Q e o U' (BlockTwo Q e o f) a e a o ∧
          PlaneFit Q e o V' (BlockTwo Q e o f) b e b o ∧
          U' e a ∧ U' f a ∧ V' e b ∧ V' f b ∧ ¬ Equivalent U' V' ∧
          (∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔ Equivalent U' H' ∨ Equivalent V' H') ∧
          ∃ Y', TableAction K Y' ∧ TableAction L Y' ∧ Y' e e ∧
            (∀ x z a b c, Y' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
              FramePoint Q e o f z a c) ∧ SectionMove Y' U' (SectionScale Q e o g V')) ∧
        (∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
        (∀ Z', ReverseReading K L Z' → (∀ x y, Z' x y → K x y e ∧ L x y e) → Z' e f →
          PartnerRead Q e o Z' H' (SectionScale Q e o g H')) ∧
        ∃ I' J', PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
          SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J' ∧
          Equivalent (SectionAdd Q H' (SectionAdd Q I' J')) (SectionScale Q e o t B') ∧
          (∃ V', SplitMotion Q K I' V') ∧ (∃ W', SplitMotion Q K J' W') ∧
          (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
            (∀ x, SectionAdd Q (SectionScale Q e o a H')
              (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J')) x o) →
            SameRow Q a o ∧ SameRow Q b o ∧ SameRow Q c o) ∧
          ColumnPair Q e o K r H' I' o ∧ ColumnPair Q e o K r I' J' o ∧
          ColumnPair Q e o K r J' H' o ∧ ColumnPair Q e o K r I' H' o ∧
          ColumnPair Q e o K r J' I' o ∧ ColumnPair Q e o K r H' J' o ∧
          ∃ l, am_mul Q e o r l e ∧ ¬ SameRow Q l o ∧
            ColumnPair Q e o K r H' H' l ∧ ColumnPair Q e o K r I' I' l ∧
            ColumnPair Q e o K r J' J' l) := by
  obtain ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,low,high,apart,ex,all⟩ :=
    particle_area_frame w kc lp two three four neg opp ph tp tl rl gap roots td aa bb mn mm nn prod me ne diff
  have cycle := particle_cyclic_mean w kc lp two three neg test.1 dual.1 back xy xz
  have mixed := particle_cyclic_mixed w two three neg mn row left right cycle.1
  have unique := particle_cyclic_unique w kc two three neg mn mm nn prod td row left right
  have bx := particle_line_unit_product w kc two three pb.1 fg hf.2.2 hg.2.2
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  refine ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,low,high,apart,ex,?_⟩
  intro T' exchange
  have old := all T' exchange
  refine ⟨⟨old.1.1,?_,?_⟩,old.2⟩
  · intro H' ph' unit
    obtain ⟨I',pi,ih⟩ := old.1.2.1 H' ph'
    obtain ⟨J',pj,ji,hj,_⟩ := particle_tripod_sum w kc lp two three neg test.1 dual.1 cl back xy xz
      unique pb bx ((test.2.1 xy e).mp bx) ((dual.2.1 xz e).mp bx) ph' pi unit
      (am_one_right w rt) rt ih
    exact ⟨I',J',pi,pj,ih,ji,hj⟩
  refine particle_closure_select w kc lp two three neg test.1 dual.1 back xy xz inv
    ph first second fr gr fs gs phaseGap norm mixed exchange.2.2.1 ?_
  intro H' I' ph' unit fixed pi ih
  have base := old.1.2.2 H' I' ph' unit fixed pi ih
  exact ⟨base.2.1,fun axis => (base.2.2 axis).1⟩

#print axioms particle_closure_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
