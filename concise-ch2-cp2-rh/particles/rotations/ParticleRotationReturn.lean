import ParticleRotationFrame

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

/-- At every admitted unit the area test preserves the product. The
    fixed cyclic motion imposes a separate restriction. -/
theorem particle_rotation_return (given : (∃ x y, Q x y) ∧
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
          let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
            SectionAdd Q (SectionScale Q e o a H')
              (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
          let basis := fun (H' I' J' : X → X → Prop) =>
            (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
              PowerSpace Q e o K r (mix H' I' J' a b c)) ∧
            ∀ D', PowerSpace Q e o K r D' →
              ∃ a b c, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Equivalent (mix H' I' J' a b c) D' ∧
                ∀ u v w, Aligned Q e u → Aligned Q e v → Aligned Q e w → Equivalent (mix H' I' J' u v w) D' →
                  SameRow Q a u ∧ SameRow Q b v ∧ SameRow Q c w
          let apart := fun (H' I' : X → X → Prop) =>
            (∀ D', ¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o G' D' x)) ∧
            (¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o F' I' x)) ∧
            (¬ ∀ x, Equivalent (OuterReading Q e o G' H' x) (OuterReading Q e o G' I' x))
          let axis := fun (H' I' J' : X → X → Prop) =>
            (∀ x y z, AreaOutput Q e o f H' x y → AreaOutput Q e o f H' y z → IntrinsicSum Q x z o) ∧
            (∀ x y u v a, AreaOutput Q e o f H' x u → AreaOutput Q e o f H' y v →
              wa Q e f o x y a → wa Q e f o u v a) ∧
            MotionGain Q e o (AreaOutput Q e o f H') H' e ∧
            MotionGain Q e o (AreaOutput Q e o f H') I' g ∧ MotionGain Q e o (AreaOutput Q e o f H') J' g
          let area := fun (T' : X → X → Prop) =>
            ∀ x y u v a, T' x u → T' y v → wa Q e f o x y a → wa Q e f o u v a
          let diagonal := fun (T' : X → X → Prop) =>
            ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧
              MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
          let reciprocal := fun (T' : X → X → Prop) =>
            ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧ am_mul Q e o a b e ∧
              MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
          let pulled := fun (T' H' I' J' A' B' C' : X → X → Prop) =>
            PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧ PowerSpace Q e o K r C' ∧
            SectionMove T' A' H' ∧ SectionMove T' B' I' ∧ SectionMove T' C' J'
          let table := fun (T' U' D' H' : X → X → Prop) =>
            ∀ a y v z, T' y v →
              (OuterReading Q e o U' D' a y z ↔ OuterReading Q e o U' H' a v z)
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
          (∀ H' I' J', cycle H' I' J' → read H' I' J' →
            read I' J' H' ∧ read J' H' I' ∧
            TableAction L (AreaOutput Q e o f H') ∧ TableAction L (AreaOutput Q e o f I') ∧
            TableAction L (AreaOutput Q e o f J')) ∧
          (∀ H' I' J', cycle H' I' J' → read H' I' J' →
            ∃ i c h, H' e i ∧ I' e c ∧ J' e h ∧ am_mul Q e o m i c ∧ am_mul Q e o m c h ∧
              am_mul Q e o m h i ∧ ¬ SameRow Q i o ∧ ¬ SameRow Q c o ∧ ¬ SameRow Q h o ∧
              ¬ SameRow Q i c ∧ ¬ SameRow Q c h ∧ ¬ SameRow Q h i ∧
              apart H' I' ∧ apart I' J' ∧ apart J' H') ∧
          (∀ a b, NormAt Q e o a e → NormAt Q e o b e → ∃ T', TableAction K T' ∧ TableAction L T' ∧
            MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b ∧
            ∀ U', TableAction K U' → MotionGain Q e o U' F' a → MotionGain Q e o U' G' b → Equivalent T' U') ∧
          (∀ T' U', TableAction K T' → TableAction K U' → diagonal T' → diagonal U' →
            Equivalent (Chain T' U') (Chain U' T')) ∧
          (∀ T', TableAction K T' →
            (∀ H', PowerSpace Q e o K r H' → ∃ D', PowerSpace Q e o K r D' ∧ SectionMove T' D' H') ∧
            (∀ H' D', PowerSpace Q e o K r H' → PowerSpace Q e o K r D' →
              (table T' F' D' H' ↔ SectionMove T' D' H') ∧ (table T' G' D' H' ↔ SectionMove T' D' H')) ∧
            TableAction K (Chain T' (am_mul Q e o g)) ∧ TableAction L (Chain T' (am_mul Q e o g)) ∧
              ¬ Equivalent T' (Chain T' (am_mul Q e o g))) ∧
          area R' ∧
          ∀ H' I' J', cycle H' I' J' → read H' I' J' →
            basis H' I' J' ∧ axis H' I' J' ∧ axis I' J' H' ∧ axis J' H' I' ∧
            (∃ u v i, Chain R' (AreaOutput Q e o f H') e u ∧ Chain (AreaOutput Q e o f H') R' e v ∧
              H' u i ∧ ¬ H' v i) ∧
            (∃ A' B' C', pulled (AreaOutput Q e o f H') H' I' J' A' B' C' ∧
              read A' B' C' ∧ read B' C' A' ∧ read C' A' B' ∧ ¬ cycle A' B' C') ∧
            (∀ 𝒮 : (X → X → Prop) → Prop, (∀ D', 𝒮 D' → PowerSpace Q e o K r D') →
              LinearFamily Q e o 𝒮 → (∀ D' E', 𝒮 D' → Equivalent D' E' → 𝒮 E') →
              (∀ D' E', 𝒮 D' → SectionMove R' E' D' → 𝒮 E') →
              (∀ D' E', 𝒮 D' → SectionMove (AreaOutput Q e o f H') E' D' → 𝒮 E') →
              LiveFamily Q o 𝒮 → ∀ D', PowerSpace Q e o K r D' → 𝒮 D') ∧
            (∀ T' V', TableAction K T' → TableAction K V' →
              ((∀ x y z, T' x y → V' x z → ∀ t,
                (H' y t ↔ H' z t) ∧ (I' y t ↔ I' z t) ∧ (J' y t ↔ J' z t)) ↔
                Equivalent T' V' ∨ Equivalent V' (Chain T' (am_mul Q e o g)))) ∧
            (∀ T', TableAction K T' → ∀ A' B' C', PowerSpace Q e o K r A' →
              PowerSpace Q e o K r B' → PowerSpace Q e o K r C' →
              SectionMove T' A' H' → SectionMove T' B' I' → SectionMove T' C' J' →
              ((∀ x u p, AreaOutput Q e o f B' x u → AreaOutput Q e o f A' u p →
                AreaOutput Q e o f C' x p) ↔ area T') ∧
              (area T' → read A' B' C' ∧ read B' C' A' ∧ read C' A' B' ∧
                TableAction L (AreaOutput Q e o f A') ∧ TableAction L (AreaOutput Q e o f B') ∧
                TableAction L (AreaOutput Q e o f C')) ∧
              (cycle A' B' C' ↔ diagonal T') ∧
              (cycle A' B' C' ∧ read A' B' C' ↔ reciprocal T'))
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
    particle_rotation_frame w kc lp two three four neg opp ph bz norm tp tl rl gap roots td dp dl sum aa bb mg mm nn mn me ne dist⟩

#print axioms particle_rotation_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
