import ParticleTurnsFrame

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

/-- At every admitted unit, the three turns act on both tables.
    Their coordinate readings recover the centered thirds, and their
    joint signs exhaust the relative gains of the three quadratics. -/
theorem particle_turns_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=

      ∃ f r t k g h l p d, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      IntrinsicSum Q e g o ∧ IntrinsicSum Q r h o ∧
      am_mul Q e o t l g ∧ am_mul Q e o t p r ∧ IntrinsicSum Q e l p ∧
      am_mul Q e o t d e ∧ IntrinsicSum Q d l o ∧ IntrinsicSum Q d p e ∧
      ¬ SameRow Q p l ∧ (∃ c, IntrinsicSum Q l l c ∧ IntrinsicSum Q p c o) ∧
      (¬ ∃ a b, IntrinsicSum Q a a l ∧ IntrinsicSum Q a b p ∧ IntrinsicSum Q b b l) ∧
      PlaneFrame Q e o e e f ∧
      SharedAtom Q e o K L (PowerSpace Q e o K e) ∧ SharedAtom Q e o K L (PowerSpace Q e o K r) ∧
      (∃ a b, SixthPair Q e o a b) ∧
      ∀ a b, SixthPair Q e o a b →
        Critical Q e o a ∧ Critical Q e o b ∧
        ∃ Z, IntrinsicSum Q b Z a ∧ NormAt Q e o Z t ∧
          (∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L Z I F R) ∧
        ∃ m n, am_mul Q e o a a m ∧ am_mul Q e o b b n ∧
        ¬ SameRow Q m e ∧ ¬ SameRow Q n e ∧ ¬ SameRow Q m n ∧
        am_mul Q e o m m n ∧ am_mul Q e o n n m ∧ am_mul Q e o m n e ∧
        (∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n) ∧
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
               let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
               let axis := fun (d : X) (H' I' J' : X → X → Prop) =>
                 TableAction K (maps d H') ∧ TableAction L (maps d H') ∧
                 PlaneDet Q e o f (maps d H') e ∧
                 (∀ x y u v a, maps d H' x u → maps d H' y v → wa Q e f o x y a → wa Q e f o u v a) ∧
                 MotionGain Q e o (maps d H') H' e ∧ MotionGain Q e o (maps d H') I' g ∧
                 MotionGain Q e o (maps d H') J' g
               let mix := fun (s : X) (H' : X → X → Prop) =>
                 (∀ u v, maps s H' e u → maps s H' f v →
                   F' u s ∧ ∃ i j k, G' u i ∧ F' v j ∧ G' v k ∧ IntrinsicSum Q s k o ∧
                     am_star Q e o s k ∧ am_mul Q e o k k l ∧
                     NormAt Q e o k d ∧ NormAt Q e o i p ∧ NormAt Q e o j p) ∧
                 (¬ ∃ a, MotionGain Q e o (maps s H') F' a) ∧
                 (¬ ∃ b, MotionGain Q e o (maps s H') G' b)
               ∀ H' I' J', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
                 SectionMove T' H' H' → PowerSpace Q e o K r I' → PowerSpace Q e o K r J' →
                 SectionMove R' I' H' → SectionMove R' J' I' → SectionMove R' H' J' →
                 (CyclicAxis Q e o r t K x y z R' T' H' ↔
                   ∃ D', PowerSpace Q e o K r D' ∧
                     ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
                       AreaOutput Q e o f D' x p) ∧
                 (CyclicAxis Q e o r t K x y z R' T' H' →
                   law H' I' J' ∧ law I' J' H' ∧ law J' H' I' ∧
                   ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
                     turn s H' ∧ turn s I' ∧ turn s J' ∧
                     returns s H' I' J' ∧ returns s I' J' H' ∧ returns s J' H' I' ∧
                     am_mul Q e o s s l ∧ NormAt Q e o s d ∧
                     mix s H' ∧ mix s I' ∧ mix s J' ∧
                     axis s H' I' J' ∧ axis s I' J' H' ∧ axis s J' H' I' ∧
                     (∀ D A B C, (∃ U', TableAction K U' ∧ TableAction L U' ∧ PlaneDet Q e o f U' D ∧
                       MotionGain Q e o U' H' A ∧ MotionGain Q e o U' I' B ∧ MotionGain Q e o U' J' C) ↔
                       NormAt Q e o D e ∧ ∃ a b c, am_mul Q e o D a A ∧ am_mul Q e o D b B ∧
                       am_mul Q e o D c C ∧ am_mul Q e o a a e ∧ am_mul Q e o b b e ∧ am_mul Q e o a b c) ∧
                     ∀ c, Aligned Q e c → ¬ SameRow Q c o →
                       (returns c H' I' J' ↔ SameRow Q c s) ∧
                       (returns c I' J' H' ↔ SameRow Q c s) ∧ (returns c J' H' I' ↔ SameRow Q c s)))) ∧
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
                ColumnPair Q e o K r J' J' l)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨t,three⟩ := add r e
  obtain ⟨k,four⟩ := add t e
  obtain ⟨g,neg⟩ := (an_group w).reversible.onto e o
  obtain ⟨h,opp⟩ := (an_group w).reversible.onto r o
  obtain ⟨d,p,l,td,tp,tl,dp,dl,diff,gap,sum,_⟩ := particle_third_balance w two three neg
  have rl := az_diff_axis w (ad_axis w (am_reverse w td)) (ad_axis w (am_zero_left (x:=e))) dl
  obtain ⟨_,lin,quad,_⟩ := particle_four_atoms w kc lp two three four
  refine ⟨f,r,t,k,g,h,l,p,d,two,three,four,neg,opp,tl,tp,gap,td,dl,dp,diff,sum,
    particle_composition_obstruction w two diff,particle_primitive_basis w,lin,quad,
    sixth_pair w,?_⟩
  intro a b ph
  obtain ⟨_,ca,cb,_⟩ := particle_factor_six w ph
  obtain ⟨z,bz,norm,_,graph⟩ := particle_factor_gap w kc lp two three ph
  obtain ⟨m,bm,aa,_⟩ := particle_trace_phase w ph neg
  obtain ⟨n,an,bb,_⟩ := particle_trace_phase w (sixth_reverse w ph) neg
  obtain ⟨me,ne,dist,mm,nn,mn,roots⟩ := particle_center_roots w ph aa bb
  obtain ⟨s,ms⟩ := add m n
  have mg := (ag_rows w am_refl am_refl
    (an_unique w (raq_neg_add w bm an (sixth_reverse w ph).2.1 ms) neg)).mp ms
  exact ⟨ca,cb,z,bz,norm,graph,m,n,aa,bb,me,ne,dist,mm,nn,mn,roots,
    particle_turns_frame w kc lp two three four neg opp ph bz norm tp tl rl gap roots td dp dl aa bb mg mm nn mn me ne dist⟩

#print axioms particle_turns_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
