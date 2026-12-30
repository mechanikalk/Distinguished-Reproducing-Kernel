import ParticleAreaSelect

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

/-- Changing the first reading separates any two tables when the
    first quadratic has nonzero length. Within each first reading,
    orthogonality separates the tables. -/
theorem particle_area_distinguish (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (low : ∀ H', PowerSpace Q e o K r H' → Equivalent (OuterReading Q e o F' H' x) H')
    (high : ∀ H', PowerSpace Q e o K r H' → Equivalent (OuterReading Q e o G' H' x) H') :
    ∀ H' I' d, PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
        ColumnPair Q e o K r H' H' d → ¬ SameRow Q d o →
        (¬ ∀ a, Equivalent (OuterReading Q e o F' H' a) (OuterReading Q e o G' I' a)) ∧
        (ColumnPair Q e o K r I' H' o →
          (¬ ∀ a, Equivalent (OuterReading Q e o F' H' a) (OuterReading Q e o F' I' a)) ∧
          (¬ ∀ a, Equivalent (OuterReading Q e o G' H' a) (OuterReading Q e o G' I' a))) := by
  intro H' I' d ph pi hh live
  constructor
  · intro same
    have blank : ∀ y, H' y o := by
      intro y
      obtain ⟨b,hb⟩ := (particle_span w kc two three ph.1 y).1
      have basis := particle_primitive_basis w
      obtain ⟨a,c,ga,_,ac⟩ := (same e y b).mp ⟨e,b,(first e e).mpr basis.2.1,hb,am_one_left⟩
      have ao := ap_unique w ((second e a).mp ga) basis.2.2.2
      exact particle_section_rows w kc ph.1 hb ((am_zero w ac).mpr (.inl ao))
    exact live (particle_metric_single w kc lp two three all ph hh ((particle_metric_separation w kc lp two three all ph).mpr blank H' ph))
  intro ih
  have apart : ¬ Equivalent H' I' :=
    fun eq => live (particle_metric_single w kc lp two three all ph (particle_metric_move hh eq am_refl) ih)
  have test : ∀ U', (∀ H', PowerSpace Q e o K r H' → Equivalent (OuterReading Q e o U' H' x) H') →
      ¬ ∀ a, Equivalent (OuterReading Q e o U' H' a) (OuterReading Q e o U' I' a) := by
    intro U' read same
    apply apart
    intro y z
    exact ⟨fun hit => (read I' pi y z).mp ((same x y z).mp ((read H' ph y z).mpr hit)),
      fun hit => (read H' ph y z).mp ((same x y z).mpr ((read I' pi y z).mpr hit))⟩
  exact ⟨test F' low,test G' high⟩

/-- The same frame carries the two return gains and every area comparison. -/
theorem particle_area_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (tp : am_mul Q e o t p r) (tl : am_mul Q e o t l g)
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
          (∀ H', PowerSpace Q e o K r H' → ∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H') ∧
          ∀ H' I', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e → SectionMove T' H' H' →
            PowerSpace Q e o K r I' → SectionMove R' I' H' →
            (∀ a u v s p q b d, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
              AreaOutput Q e o f H' u s → AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q →
              IntrinsicSum Q p q b → IntrinsicSum Q b s d → am_mul Q e o t a d) ∧
            (CyclicAxis Q e o r t K x y z R' T' H' ↔
              ∃ u v p q, AreaOutput Q e o f H' e u ∧ AreaOutput Q e o f I' e v ∧
                AreaOutput Q e o f I' u p ∧ AreaOutput Q e o f H' v q ∧ IntrinsicSum Q p q o) ∧
            (CyclicAxis Q e o r t K x y z R' T' H' →
              (∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) ∧
              ∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
                AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o)) ∧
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
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,_,_,_,
    low,high,_,_,mixed,_,_,
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
      _,_,_,_,_,_,_,_,_,laws,_,_,s,_,_,_,six,_,_,_,_,read,_⟩,_⟩ :=
    particle_metric_frame w kc lp two three four neg opp ph tp tl rl gap roots td aa bb mn mm nn prod me ne diff
  have basis := particle_primitive_basis w
  obtain ⟨_,_,_,_,_,_,_,T',tk,tl',ef,fe,swap⟩ := particle_primitive_swap w kc lp basis first second
  obtain ⟨Z',rev,cells,pin⟩ := (particle_reverse_all w kc lp basis.2.1).mp basis
  have unique := particle_cyclic_unique w kc two three neg mn mm nn prod td row left right
  have bx := particle_line_unit_product w kc two three pb.1 fg hf.2.2 hg.2.2
  refine ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,low.2.1,high.2.1,
    particle_area_distinguish w kc lp two three first second laws.1
      (x:=x) (fun H' ph => (low.2.1 H' ph).2) (fun H' ph => (high.2.1 H' ph).2),⟨T',tk,tl',ef,fe,swap⟩,?_⟩
  rintro V' ⟨_,_,hit,_,exchange⟩
  have joint := particle_tripod_joint w kc lp two three four neg mn fr gr aa bb first second
    six laws.1 read pb fg test.2.1 test.1 cl mixed hit exchange rev cells pin dual.1
    back xy xz unique bx ((test.2.1 xy e).mp bx) ((dual.2.1 xz e).mp bx)
  exact ⟨particle_area_select w kc lp two three neg test.1 dual.1 cl back xy xz mn first second
    fr gr aa bb mixed hit joint.1,joint.2.2⟩

#print axioms particle_area_distinguish
#print axioms particle_area_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
