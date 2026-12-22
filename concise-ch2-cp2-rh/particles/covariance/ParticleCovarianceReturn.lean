import ParticleCovarianceFrame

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

variable {A' B' C' D' E' U' V' W' : X → X → Prop}

variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Recovering the cycle and both ratios from the locked input. -/
theorem particle_covariance_return (given : (∃ x y, Q x y) ∧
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
          let cycle := fun (H' I' J' : X → X → Prop) =>
            PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
            SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
          let read := fun (H' I' J' : X → X → Prop) =>
            TableAction K (AreaOutput Q e o f H') ∧
            ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
          let change := fun (T' R' U' : X → X → Prop) =>
            ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v)
          let follows := fun (R' H' I' J' : X → X → Prop) =>
            SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
          let hasMate := fun (U' : X → X → Prop) =>
            ∃ V', TableAction K V' ∧ ∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x
          let area := fun (T' : X → X → Prop) =>
            ∀ x y u v a, T' x u → T' y v → wa Q e f o x y a → wa Q e f o u v a
          let diagonal := fun (T' : X → X → Prop) =>
            ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧
              MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
          let pulled := fun (T' H' I' J' A' B' C' : X → X → Prop) =>
            PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧ PowerSpace Q e o K r C' ∧
            SectionMove T' A' H' ∧ SectionMove T' B' I' ∧ SectionMove T' C' J'
          (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧
            ¬ SameRow Q i k) ∧
          (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
            ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
            am_mul Q e o j Z e ∧ am_star Q e o i k ∧
            (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) ∧
          (∀ i, (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e) ↔
            ∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧
              ∀ A' B' C', cycle A' B' C' → read A' B' C' → A' e i →
                Equivalent H' A' ∧ Equivalent I' B' ∧ Equivalent J' C') ∧
          area R' ∧
          (∃ T₀, TableAction K T₀ ∧ area T₀ ∧ ¬ diagonal T₀) ∧
          ∀ T', TableAction K T' →
          ∃ U' V', TableAction K U' ∧ TableAction L U' ∧ TableAction K V' ∧ TableAction L V' ∧
            change T' R' U' ∧ change T' S' V' ∧
            (∀ N', change T' R' N' → Equivalent N' U') ∧
            (∀ N', change T' S' N' → Equivalent N' V') ∧
            (∀ u v, U' u v ↔ V' v u) ∧
            (∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x) ∧
            (Equivalent U' R' ↔ diagonal T') ∧
            (∃ W' Z' D' E', PairResolution Q e o W' Z' ∧
              PowerSpace Q e o K e W' ∧ PowerSpace Q e o K e Z' ∧
              PowerSpace Q e o K r D' ∧ PowerSpace Q e o K r E' ∧
              SectionMove T' W' F' ∧ SectionMove T' Z' G' ∧ SectionMove T' D' A' ∧ SectionMove T' E' B' ∧
              SectionProduct Q e o W' W' D' ∧ SectionProduct Q e o W' Z' E' ∧
              MotionGain Q e o U' W' a ∧ MotionGain Q e o U' Z' b ∧
              MotionGain Q e o V' W' b ∧ MotionGain Q e o V' Z' a ∧
              SplitMotion Q K E' U' ∧ SplitMotion Q K E' V' ∧ ¬ Equivalent U' V' ∧
              (∀ N', SplitMotion Q K E' N' → Equivalent N' U' ∨ Equivalent N' V') ∧
              (∀ q, CensusGain Q e o K U' V' D' q ↔ SameRow Q q l) ∧
              (∀ q, CensusGain Q e o K U' V' E' q ↔ SameRow Q q p)) ∧
            ∀ H' I' J', cycle H' I' J' → read H' I' J' →
              (∀ x y u v h, R' x y → AreaOutput Q e o f H' x u →
                AreaOutput Q e o f I' x v → AreaOutput Q e o f J' x h →
                ∃ p q d, IntrinsicSum Q y y p ∧ IntrinsicSum Q u v q ∧
                  IntrinsicSum Q q h d ∧ IntrinsicSum Q p d x) ∧
              (∃ A' B' C', pulled T' H' I' J' A' B' C') ∧
              ∀ A' B' C', pulled T' H' I' J' A' B' C' →
                follows U' A' B' C' ∧
                (∀ D', TableAction K D' →
                  (follows D' A' B' C' ↔ Equivalent D' U' ∨ Equivalent D' (Chain U' (am_mul Q e o g)))) ∧
                (∀ D', TableAction K D' → hasMate D' → follows D' A' B' C' → Equivalent D' U') ∧
                TableAction K (Chain U' (am_mul Q e o g)) ∧ TableAction L (Chain U' (am_mul Q e o g)) ∧
                ¬ Equivalent U' (Chain U' (am_mul Q e o g)) ∧
                follows (Chain U' (am_mul Q e o g)) A' B' C' ∧
                ¬ hasMate (Chain U' (am_mul Q e o g)) ∧
                ((∀ x u p, AreaOutput Q e o f B' x u → AreaOutput Q e o f A' u p →
                  AreaOutput Q e o f C' x p) ↔ area T') ∧
                (area T' → read A' B' C' ∧ read B' C' A' ∧ read C' A' B') ∧
                ((∀ x y, U' x y ↔ ∃ u v h p q d, AreaOutput Q e o f A' x u ∧
                    AreaOutput Q e o f B' x v ∧ AreaOutput Q e o f C' x h ∧
                    IntrinsicSum Q y y p ∧ IntrinsicSum Q u v q ∧
                    IntrinsicSum Q q h d ∧ IntrinsicSum Q p d x) ↔ area T')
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
    particle_covariance_frame w kc lp two three four neg opp ph bz norm tp tl rl gap roots td dp dl sum aa bb mg mm nn mn me ne dist⟩

#print axioms particle_covariance_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
