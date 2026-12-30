import ParticleMetricFrame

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

/-- At every admitted unit, derive the quadratic pairing and measure
    the cyclic responses common to both first weights. -/
theorem particle_metric_return (given : (∃ x y, Q x y) ∧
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
      (∀ F : (X → X → Prop) → X → Prop,
      (∀ H' a b, PowerSpace Q e o K r H' → F H' a → F H' b → SameRow Q a b) →
      (∀ H' s a b, PowerSpace Q e o K r H' → am_mul Q e o s a b → F H' a →
        F (SectionScale Q e o s H') b) →
      (∀ T' H' J' a, TableAction K T' → TableAction L T' →
        PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
        SectionMove T' H' J' → F H' a → F J' a) →
      ∀ H' a, PowerSpace Q e o K r H' → F H' a → SameRow Q a o) ∧
      (∃ a b, SixthPair Q e o a b) ∧
      ∀ a b, SixthPair Q e o a b →
        Critical Q e o a ∧ Critical Q e o b ∧
        (∃ z, IntrinsicSum Q b z a ∧ NormAt Q e o z t ∧
          ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L z I F R) ∧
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
          (∀ Φ Ψ, AreaProduct Q e o f Φ F' → AreaProduct Q e o f Ψ G' →
            ∀ T', (TableAction K T' ∧ JointGain Q e o T' Φ e ∧ JointGain Q e o T' Ψ e) ↔
              (TableAction K T' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove T' H' H')) ∧
          (∀ T', (TableAction K T' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove T' H' H') ↔
            Equivalent T' (am_mul Q e o e) ∨ Equivalent T' (am_mul Q e o m) ∨
              Equivalent T' (am_mul Q e o n)) ∧
          (∀ Φ, Coupling Q e o t K Φ ↔
              (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
              (∀ x, PowerSpace Q e o K r (Φ x))) ∧
          let resolution := fun (i : X) (F' : X → X → Prop) =>
            let reads := fun Φ : X → X → X → Prop => Coupling Q e o t K Φ ∧
              ∀ y, AxisWeight Q e o K L i (fun v z => Φ v y z)
            (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
              ∃ Φ, reads Φ ∧ Φ x x a ∧ Φ x y b ∧ Φ x z c ∧
                ∀ Ψ, reads Ψ → Ψ x x a → Ψ x y b → Ψ x z c → ∀ u, Equivalent (Φ u) (Ψ u)) ∧
            (∀ H', PowerSpace Q e o K r H' → reads (OuterReading Q e o F' H') ∧
              Equivalent (OuterReading Q e o F' H' x) H') ∧
            (∀ Φ, reads Φ → ∀ u, Equivalent (Φ u) (OuterReading Q e o F' (Φ x) u))
          resolution o F' ∧ resolution e G' ∧
          CycleReading Q e o K r R' B' (CyclicMean Q e o t x y z) ∧
          (∀ F, CycleReading Q e o K r R' B' F →
            (∀ H' a, PowerSpace Q e o K r H' → (F H' a ↔ CyclicMean Q e o t x y z H' a)) ∧
            ¬ (∀ T' H' I' a, TableAction K T' → TableAction L T' →
              PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
              SectionMove T' H' I' → F H' a → F I' a)) ∧
          (∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
            Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
            ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j) ∧
          (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
            ∃ H', PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
              ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J') ∧
          (∀ H', PowerSpace Q e o K r H' →
            (SectionMove R' H' H' ↔ ∃ a, Aligned Q e a ∧ Equivalent H' (SectionScale Q e o a B'))) ∧
          (∃ U' V' W', PowerSpace Q e o K r U' ∧ PowerSpace Q e o K r V' ∧ PowerSpace Q e o K r W' ∧
            U' x e ∧ U' y o ∧ U' z o ∧ V' x o ∧ V' y e ∧ V' z o ∧ W' x o ∧ W' y o ∧ W' z e ∧
            CyclicMean Q e o t x y z U' d ∧ CyclicMean Q e o t x y z V' d ∧
            CyclicMean Q e o t x y z W' d ∧
            PlaneFit Q e o U' (BlockTwo Q e o f) d d d o ∧
            SectionMove R' U' V' ∧ SectionMove R' V' W' ∧ SectionMove R' W' U' ∧
            (¬ ∃ a, SectionRatio Q e o U' V' a) ∧ (¬ ∃ a, SectionRatio Q e o V' W' a) ∧
            (¬ ∃ a, SectionRatio Q e o W' U' a) ∧
            (¬ ∃ q, CensusGain Q e o K R' S' U' q) ∧
            (¬ ∃ q, CensusGain Q e o K R' S' V' q) ∧
            (¬ ∃ q, CensusGain Q e o K R' S' W' q) ∧
            Equivalent (SectionAdd Q U' (SectionAdd Q V' W')) B' ∧
            (∀ F' u v, R' u v → ∀ h j,
              (OuterReading Q e o F' U' h u j ↔ OuterReading Q e o F' V' h v j) ∧
              (OuterReading Q e o F' V' h u j ↔ OuterReading Q e o F' W' h v j) ∧
              (OuterReading Q e o F' W' h u j ↔ OuterReading Q e o F' U' h v j)) ∧
            (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
              let H' := SectionAdd Q (SectionScale Q e o a U')
                (SectionAdd Q (SectionScale Q e o b V') (SectionScale Q e o c W'))
              PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
              ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J') ∧
            ((∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
              ∃ a, ColumnPair Q e o K r H' I' a) ∧
            (∀ H' I' a b, PowerSpace Q e o K r I' →
              ColumnPair Q e o K r H' I' a → ColumnPair Q e o K r H' I' b → SameRow Q a b) ∧
            (∀ y, ∃ C', QuadraticColumn Q e o K r y C' ∧
              (∀ J', QuadraticColumn Q e o K r y J' → Equivalent C' J') ∧
              ∀ H' a, PowerSpace Q e o K r H' → (ColumnPair Q e o K r H' C' a ↔ H' y a)) ∧
            (∀ H' I' a b, ColumnPair Q e o K r H' I' a → ColumnPair Q e o K r I' H' b →
              am_star Q e o a b) ∧
            (∀ T' H' I' F' G' a, TableAction K T' → SectionMove T' H' F' → SectionMove T' I' G' →
              ColumnPair Q e o K r H' I' a → ColumnPair Q e o K r F' G' a) ∧
            (∀ H', PowerSpace Q e o K r H' →
              ((∀ I', PowerSpace Q e o K r I' → ColumnPair Q e o K r H' I' o) ↔ ∀ x, H' x o)) ∧
            (∀ I' (F : (X → X → Prop) → X → Prop), PowerSpace Q e o K r I' →
              (∀ y C' b c, QuadraticColumn Q e o K r y C' → I' y b → am_star Q e o b c → F C' c) →
              (∀ H' s a b, PowerSpace Q e o K r H' → F H' a → am_mul Q e o s a b →
                F (SectionScale Q e o s H') b) →
              (∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
                F H' a → F J' b → IntrinsicSum Q a b c → F (SectionAdd Q H' J') c) →
              (∀ H' J' a b, PowerSpace Q e o K r H' → F H' a → Equivalent H' J' → SameRow Q a b →
                F J' b) →
              (∀ H' a b, PowerSpace Q e o K r H' → F H' a → F H' b → SameRow Q a b) →
              ∀ H' a, PowerSpace Q e o K r H' → (F H' a ↔ ColumnPair Q e o K r H' I' a))) ∧
            (∀ H', PowerSpace Q e o K r H' →
              ∃ a, ColumnPair Q e o K r H' H' a ∧ ro_real_square Q e o a ∧
                (SameRow Q a o ↔ ∀ x, H' x o)) ∧
            (¬ ColumnPair Q e o K r U' V' o ∧ ¬ ColumnPair Q e o K r V' W' o ∧
              ¬ ColumnPair Q e o K r W' U' o) ∧
            ∃ s j p h, IntrinsicSum Q t t s ∧ am_mul Q e o s t j ∧ am_mul Q e o j t p ∧
              IntrinsicSum Q k e h ∧ ¬ SameRow Q p o ∧
              (∀ H' a b, PowerSpace Q e o K r H' → ColumnPair Q e o K r H' B' a →
                CyclicMean Q e o t x y z H' b → am_mul Q e o s a b) ∧
              (∃ I' J' c, QuadraticColumn Q e o K r e I' ∧ QuadraticColumn Q e o K r f J' ∧
                MotionGain Q e o R' I' m ∧ MotionGain Q e o R' J' n ∧
                ColumnPair Q e o K r I' I' t ∧ ColumnPair Q e o K r J' J' t ∧
                ColumnPair Q e o K r B' B' c ∧ am_mul Q e o s c e ∧
                ColumnPair Q e o K r I' J' o ∧ ColumnPair Q e o K r J' I' o ∧
                ColumnPair Q e o K r I' B' o ∧ ColumnPair Q e o K r B' I' o ∧
                ColumnPair Q e o K r J' B' o ∧ ColumnPair Q e o K r B' J' o) ∧
              (∃ α β, am_mul Q e o p α h ∧ am_mul Q e o p β g ∧
              ¬ SameRow Q α o ∧ ¬ SameRow Q β o ∧
              ColumnPair Q e o K r U' U' α ∧ ColumnPair Q e o K r V' V' α ∧
              ColumnPair Q e o K r W' W' α ∧
              ColumnPair Q e o K r U' V' β ∧ ColumnPair Q e o K r V' W' β ∧
              ColumnPair Q e o K r W' U' β ∧
              ColumnPair Q e o K r U' W' β ∧ ColumnPair Q e o K r V' U' β ∧
              ColumnPair Q e o K r W' V' β)) ∧
          ¬ PreservesDiagonal Q e o t K R' ∧ ¬ PreservesDiagonal Q e o t K S'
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
    particle_cyclic_scalar w kc lp two,sixth_pair w,?_⟩
  intro a b ph
  obtain ⟨_,ca,cb,_⟩ := particle_factor_six w ph
  obtain ⟨z,bz,norm,_,graph⟩ := particle_factor_gap w kc lp two three ph
  obtain ⟨m,bm,aa,_⟩ := particle_trace_phase w ph neg
  obtain ⟨n,an,bb,_⟩ := particle_trace_phase w (sixth_reverse w ph) neg
  obtain ⟨me,ne,dist,mm,nn,mn,roots⟩ := particle_center_roots w ph aa bb
  obtain ⟨s,ms⟩ := add m n
  have mg := (ag_rows w am_refl am_refl
    (an_unique w (raq_neg_add w bm an (sixth_reverse w ph).2.1 ms) neg)).mp ms
  exact ⟨ca,cb,⟨z,bz,norm,graph⟩,m,n,aa,bb,me,ne,dist,mm,nn,mn,roots,
    particle_metric_frame w kc lp two three four neg opp ph tp tl rl gap roots td aa bb mg mm nn mn me ne dist⟩

#print axioms particle_metric_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
