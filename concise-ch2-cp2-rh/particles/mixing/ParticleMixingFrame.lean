import ParticleMixingCycle
import ParticleMixingSelect
import ParticleMixingCommute
import ParticleMixingSix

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

/-- Recover the two spaces and their motions in the same frame. -/
theorem particle_mixing_frame (w : rw_marked Q e o f M D₀ P)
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
      let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
      let sameCube := fun (H' C' : X → X → Prop) =>
        ∃ i k q, H' e i ∧ C' e k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
      let carries := fun (T' U' H' V' C' : X → X → Prop) =>
        ∀ x u y v, T' x u → T' y v → ∀ z,
          OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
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
      let six := fun (H' I' J' : X → X → Prop) (a b c d u v : X) =>
        CrossEvaluation Q e o F' G' (mix H' I' J' a b c) (mix H' I' J' d u v)
      let apart := fun (H' I' : X → X → Prop) =>
        (∀ D', ¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o G' D' x)) ∧
        (¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o F' I' x)) ∧
        (¬ ∀ x, Equivalent (OuterReading Q e o G' H' x) (OuterReading Q e o G' I' x))
      let diagonal := fun (T' : X → X → Prop) =>
        ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧
          MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
      let keeps := fun (T' U' : X → X → Prop) =>
        ∀ H', PowerSpace Q e o K r H' → ∃ C', PowerSpace Q e o K r C' ∧ carries T' U' H' U' C'
      let joint := fun (T' : X → X → Prop) =>
        ∀ H', PowerSpace Q e o K r H' → ∃ C', PowerSpace Q e o K r C' ∧
          carries T' F' H' F' C' ∧ carries T' G' H' G' C'
      let retains := fun (T' U' : X → X → Prop) =>
        ∃ H' C', exactGraph H' ∧ exactGraph C' ∧ carries T' U' H' U' C'
      let turn := fun (T' : X → X → Prop) =>
        TableAction K T' ∧ T' e e ∧ (∀ x y z, T' x y → T' y z → SameRow Q x z) ∧
        ¬ (∀ x y, T' x y → SameRow Q x y)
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
      (∀ T', TableAction K T' →
        (keeps T' F' ∧ keeps T' G' ↔ diagonal T') ∧
        (joint T' ↔ ∃ s, NormAt Q e o s e ∧ Equivalent T' (am_mul Q e o s)) ∧
        ∀ H' C' i, PowerSpace Q e o K r H' → PowerSpace Q e o K r C' →
          H' e i → ¬ SameRow Q i o → carries T' F' H' F' C' → diagonal T') ∧
      (∀ a b, NormAt Q e o a e → NormAt Q e o b e → ∃ T', TableAction K T' ∧ TableAction L T' ∧
        MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b ∧
        ∀ U', TableAction K U' → MotionGain Q e o U' F' a → MotionGain Q e o U' G' b → Equivalent T' U') ∧
      (∀ T' U', TableAction K T' → TableAction K U' → keeps T' F' → keeps T' G' →
        keeps U' F' → keeps U' G' → Equivalent (Chain T' U') (Chain U' T')) ∧
      (∀ H' I' J', cycle H' I' J' → read H' I' J' →
        (∀ a b c d u v, Aligned Q e a → Aligned Q e b → Aligned Q e c →
          Aligned Q e d → Aligned Q e u → Aligned Q e v → Coupling Q e o t K (six H' I' J' a b c d u v)) ∧
        (∀ Φ, Coupling Q e o t K Φ →
          ∃ a b c d u v, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧
            Aligned Q e d ∧ Aligned Q e u ∧ Aligned Q e v ∧
            (∀ x, Equivalent (six H' I' J' a b c d u v x) (Φ x)) ∧
            ∀ A B C D U V, Aligned Q e A → Aligned Q e B → Aligned Q e C →
              Aligned Q e D → Aligned Q e U → Aligned Q e V →
              (∀ x, Equivalent (six H' I' J' A B C D U V x) (Φ x)) →
              SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D ∧ SameRow Q u U ∧ SameRow Q v V)) ∧
      ∃ T', turn T' ∧ TableAction L T' ∧
        (∀ U', turn U' → Equivalent U' T') ∧ MotionGain Q e o T' F' e ∧ MotionGain Q e o T' G' g ∧
        (∀ x z a b c, T' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
          FramePoint Q e o f z a c) ∧
      (∀ V', TableAction K V' → V' e e →
        (retains V' F' ↔ Equivalent V' (am_mul Q e o e)) ∧
        (retains V' G' ↔ Equivalent V' (am_mul Q e o e) ∨ Equivalent V' T')) ∧
      (∀ H' I' J', cycle H' I' J' → read H' I' J' →
        basis H' I' J' ∧
        let U' := mix H' I' J' l p p
        exactGraph U' ∧ ¬ sameCube H' U' ∧
        (∀ i, H' e i → ∃ u, U' e u ∧ IntrinsicSum Q i u o) ∧
        carries T' F' (SectionScale Q e o g U') F' H' ∧ carries T' G' U' G' H' ∧
        ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
          carries T' G' (mix H' I' J' a b c) G' H' →
          SameRow Q a l ∧ SameRow Q b p ∧ SameRow Q c p) := by
  obtain ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mid,allowed,law,low,high,_,cycles,
    witness,_,_,equation,image,rotate,six⟩ :=
    particle_mean_frame w kc lp two three four neg opp ph phaseGap norm tp tl rl gap roots
      td dp dl' aa bb mn mm nn prod me ne diff
  have means := particle_cyclic_mean w kc lp two three neg test.1 dual.1 back xy xz
  have mixed := particle_cyclic_mixed w two three neg mn row left right means.1
  have unique := particle_cyclic_unique w kc two three neg mn mm nn prod td row left right
  have rd := ad_axis w (am_reverse w td)
  obtain ⟨U',pu,_,ux,uy,uz⟩ := particle_cyclic_seed w kc two three neg mn td rd row left right
  obtain ⟨V',W',pv,pw,vx,vy,vz,wx,wy,wz,_⟩ :=
    particle_cyclic_rotate w kc lp two three neg test.1 dual.1 cl back xy xz unique pu ux uy uz
  have synth := particle_cyclic_synthesis w kc lp unique pu pv pw ux uy uz vx vy vz wx wy wz
  have onto : ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      ∃ U', PowerSpace Q e o K r U' ∧ U' x a ∧ U' y b ∧ U' z c := by
    intro a b c ra rb rc
    obtain ⟨ps,xa,yb,zc,_⟩ := synth a b c ra rb rc
    exact ⟨_,ps,xa,yb,zc⟩
  have fe := (first e e).mpr (particle_primitive_basis w).2.1
  have ea := particle_line_unit_product w kc two three pa.1 ff fe fe
  have rows := particle_mixing_rows w kc lp two three first second hf.1 hg.1 hf.2.2 hg.2.2 pa ea
  obtain ⟨all,commute⟩ := particle_mixing_commute w kc lp two three pair hf.1 hg.1 rows
  obtain ⟨T',turn,lt,un,ft,gt,carry⟩ := particle_mixing_turn w kc lp two three pair first second neg hg.1
  obtain ⟨middle,side,other⟩ := particle_mixing_thirds w neg mn gap dp dl' sum (ad_axis w mm) (ad_axis w nn)
  have rp := an_sum_axis w am_unit rl gap
  have force := particle_mixing_cycle w kc lp two three four neg first second test.1 ph.2.2 fr gr aa bb
    mm nn row left right unique onto mixed rl rp middle side other hf.1 hg.1 (fun H' ph' => (high H' ph').2)
    turn.1 lt carry ft gt Z cycles equation
  have capture := particle_mixing_capture w kc two three mixed Z R' equation
  obtain ⟨i,j,v,ri,rj,rv,fit⟩ := (particle_block_complete w kc two three pa.1).2.2.1 pa.2
  obtain ⟨D',E',pd,pe,fa,ga,_⟩ := particle_coupling_shift w kc two three first second pa fit ri rj rv
  have ax := particle_line_unit_product w kc two three pa.1 ff hf.2.2 hf.2.2
  have dx := particle_line_unit_product w kc two three pd.1 fa hf.2.2 ax
  have ex := particle_line_unit_product w kc two three pe.1 ga hg.2.2 ax
  have acts := particle_center_classify w kc lp two three pair hf.1 hg.1 pa pd pe
    hf.2.2 hg.2.2 dx ex ff fa ga roots
  have select := particle_coupling_select w kc two three mm prod me ne diff (fun V' => (acts V').2)
  refine ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mid,allowed,law,low,high,?_⟩
  intro cycle read exactGraph sameCube carries mix basis sixTables apart diagonal keeps joint retains turnTest
  refine ⟨witness,equation,image,rotate,six,rows,all,commute,?_,
    T',turn,lt,un,ft,gt,carry,?_,force⟩
  · intro H' I' J' orbit hit
    exact particle_mixing_six w kc lp two three first second select H' I' J' (force H' I' J' orbit hit).1
  obtain ⟨H',I',J',_,_,orbit,hit,_⟩ := witness
  have live : exactGraph H' := ⟨I',J',orbit,hit⟩
  obtain ⟨_,good,_,_,_,moved,_⟩ := force H' I' J' orbit hit
  exact particle_mixing_select w kc lp two three pair first second hf.1 hg.1 hf.2.2 hg.2.2 neg
    turn.1 ft gt R' capture ⟨H',live,(low H' orbit.1).1.1,(high H' orbit.1).1.1⟩
    ⟨_,H',good,live,moved⟩

#print axioms particle_mixing_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
