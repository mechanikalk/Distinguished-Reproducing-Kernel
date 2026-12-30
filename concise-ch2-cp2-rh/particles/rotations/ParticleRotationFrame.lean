import ParticleRotationLift
import ParticleRotationSigns
import ParticleRotationSpan
import ParticleRotationWitness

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

/-- Compare every second-input action in the frame which already
    realizes both first readings and the exact cyclic product. -/
theorem particle_rotation_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (phaseGap : IntrinsicSum Q b Z a) (norm : NormAt Q e o Z t) (tp : am_mul Q e o t p r) (tl : am_mul Q e o t l g)
    (rl : Aligned Q e l) (gap : IntrinsicSum Q e l p)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (td : am_mul Q e o t d e) (dp : IntrinsicSum Q d p e) (dl' : IntrinsicSum Q d l o)
    (sum : ∃ c, IntrinsicSum Q l l c ∧ IntrinsicSum Q p c o)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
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
          (cycle A' B' C' ∧ read A' B' C' ↔ reciprocal T')) := by
  obtain ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mid,allowed,law,low,high,
    witness,equation,image,rotate,six,rows,all,commute,_,_,_,_,_,_,_,_,_,force⟩ :=
    particle_mixing_frame w kc lp two three four neg opp ph phaseGap norm tp tl rl gap roots
      td dp dl' sum aa bb mn mm nn prod me ne diff
  refine ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mid,allowed,law,low,high,?_⟩
  intro cycle read mix basis apart axis area diagonal reciprocal pulled table
  refine ⟨witness,equation,image,rotate,six,all,?_,?_,?_,?_⟩
  · intro T' U' kt ku dt du
    obtain ⟨tf,tg⟩ := (rows _ kt).1.mpr dt
    obtain ⟨uf,ug⟩ := (rows _ ku).1.mpr du
    exact commute _ _ kt ku tf tg uf ug
  · intro T' kt
    have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
    refine ⟨?_,?_,particle_rotation_opposite w kc lp neg kt⟩
    · intro H' power
      obtain ⟨V',pv,move⟩ := particle_space_pull (particle_power_space w kc lp r)
        kt ((hs_same_group sol _).2.mp kt) power
      exact ⟨V',pv,fun {_ _} xy t => move _ _ t xy⟩
    intro H' D' pu pd
    exact ⟨particle_rotation_row T' (fun _ h => (low _ h).2) pu pd,
      particle_rotation_row T' (fun _ h => (high _ h).2) pu pd⟩
  · exact fun _ _ _ _ _ xu yv ax => particle_closure_area w first second fr gr ph.2.2 xu yv ax
  intro H' I' J' orbit hit
  have base := (force H' I' J' orbit hit).1
  obtain ⟨hi,hj,lh,_,_⟩ := rotate H' I' J' orbit hit
  obtain ⟨_,c,_,_,ec,_,_,_,_,_,nc,_⟩ := six H' I' J' orbit hit
  obtain ⟨pu,pv,pw,ih,ji,hj'⟩ := orbit
  have one := particle_rotation_signs w kc two three neg pu pv pw hit hi hj
  have next := particle_rotation_signs w kc two three neg pv pw pu hi hj hit
  have last := particle_rotation_signs w kc two three neg pw pu pv hj hit hi
  obtain ⟨order,example'⟩ := particle_rotation_witness w kc lp two three neg test.1 ih ec nc pu pv pw hit hi hj lh one
  have criterion := particle_rotation_kernel w kc lp two three pair hf.1 hg.1 pa pb hf.2.2 hg.2.2
    ff fg pu pv pw base
  have lift := particle_rotation_lift w kc lp neg criterion
  exact ⟨base,one,next,last,order,example',
    particle_rotation_span w kc lp two three neg pu pv pw ih ji hj' hit.1 lh one.2.2.1
      one.2.2.2.1 one.2.2.2.2 base,
    lift,particle_rotation_product w kc lp two three neg ph pair first second hf.1 hg.1 test.1 fr gr
      H' I' J' ⟨pu,pv,pw,ih,ji,hj'⟩ hit hi hj lift⟩

#print axioms particle_rotation_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
