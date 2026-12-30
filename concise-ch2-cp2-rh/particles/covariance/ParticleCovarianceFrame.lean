import ParticleCovarianceWeights
import ParticleCovarianceSelect
import ParticleCovarianceCompute
import ParticleCovarianceNecessary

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

/-- Work at one recovered unit, then move every input together.
    Recover the complementary cycle from its three area outputs
    wherever the ordered product survives. -/
theorem particle_covariance_frame (w : rw_marked Q e o f M D₀ P)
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
                IntrinsicSum Q q h d ∧ IntrinsicSum Q p d x) ↔ area T') := by
  obtain ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mid,allowed,law,low,high,
    witness,equation,image,rotate,_,_,_,general,areaR,force⟩ :=
    particle_rotation_frame w kc lp two three four neg opp ph phaseGap norm tp tl rl gap roots
      td dp dl' sum aa bb mn mm nn prod me ne diff
  refine ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mid,allowed,law,low,high,?_⟩
  intro cycle read change follows hasMate area diagonal pulled
  obtain ⟨H₀,I₀,J₀,i₀,k₀,start,exact₀,values₀⟩ := witness
  obtain ⟨_,one₀,_,_,_,example₀,_,lift₀,decision₀⟩ := force H₀ I₀ J₀ start exact₀
  refine ⟨⟨H₀,I₀,J₀,i₀,k₀,start,exact₀,values₀⟩,equation,image,areaR,?_,?_⟩
  · obtain ⟨A₀,B₀,C₀,⟨u,v,h,ah,bi,cj⟩,_,_,_,fails⟩ := example₀
    exact ⟨_,exact₀.1,one₀.2.1,fun diag =>
      fails ((decision₀ _ exact₀.1 _ _ _ u v h ah bi cj).2.2.1.mpr diag)⟩
  intro T' kt
  obtain ⟨U',ku,lu,pass,unique⟩ := particle_covariance_change w kc lp kt test.1
  obtain ⟨V',kv,lv,other,uniqueV⟩ := particle_covariance_change w kc lp kt dual.1
  have add := particle_covariance_sum w kc lp kt pass other back
  have mate : hasMate U' := ⟨V',kv,add⟩
  have pull := (general _ kt).1
  refine ⟨U',V',ku,lu,kv,lv,pass,other,unique,uniqueV,
    particle_factor_inverse w kc lp ku kv add,add,?_,
    particle_covariance_weights w kc lp two three ph kt pair pa pb ff fg test dual
      fr gr fs gs sq mid ku kv pass other add,?_⟩
  · obtain ⟨pu,pv,pw,ih,ji,hj⟩ := start
    obtain ⟨A₀,qa,ah⟩ := pull _ pu
    obtain ⟨B₀,qb,bi⟩ := pull _ pv
    obtain ⟨C₀,qc,cj⟩ := pull _ pw
    have diag := (decision₀ _ kt _ _ _ qa qb qc ah bi cj).2.2.1
    obtain ⟨⟨ua,ub,uc⟩,_,selectU,_⟩ := particle_covariance_select w kc lp neg kt
      test.1 ku pass ih ji hj ah bi cj lift₀ mate
    constructor
    · intro same
      exact diag.mp ⟨qa,qb,qc,(fun {x y} xy => ua ((same x y).mpr xy)),
        (fun {x y} xy => ub ((same x y).mpr xy)),(fun {x y} xy => uc ((same x y).mpr xy))⟩
    intro diagonalT
    obtain ⟨_,_,_,ra,rb,rc⟩ := diag.mpr diagonalT
    have ru := selectU _ test.1 test.2.2 ⟨ra,rb,rc⟩
    exact fun x y => (ru x y).symm
  intro H' I' J' orbit hit
  obtain ⟨_,one,next,_,_,_,_,lift,decision⟩ := force H' I' J' orbit hit
  obtain ⟨hi,hj,_,_,_⟩ := rotate H' I' J' orbit hit
  obtain ⟨i,j,k,ei,fk,mean,jz,_⟩ := (equation _ _ _ orbit).mp hit
  obtain ⟨pu,pv,pw,ih,ji,jh⟩ := orbit
  have mixed := particle_cyclic_mixed w two three neg mn row left right
    (particle_cyclic_mean w kc lp two three neg test.1 dual.1 back xy xz).1
  have fit := particle_shared_fit w kc two three mixed pu ei fk mean
  have formula := particle_covariance_compute w kc lp two three first second fr gr fs gs
    phaseGap test.1 dual.1 inv back pu pv pw ih fit (particle_section_aligned w kc pu.1 ei)
    (particle_section_aligned w kc pu.1 fk) jz hit hi hj one.1 next.1 areaR
  refine ⟨formula,?_,?_⟩
  · obtain ⟨A₀,qa,ah⟩ := pull _ pu
    obtain ⟨B₀,qb,bi⟩ := pull _ pv
    obtain ⟨C₀,qc,cj⟩ := pull _ pw
    exact ⟨_,_,_,qa,qb,qc,ah,bi,cj⟩
  rintro A₀ B₀ C₀ ⟨qa,qb,qc,ah,bi,cj⟩
  obtain ⟨moves,both,selected,ko,lo,apart,also,no⟩ :=
    particle_covariance_select w kc lp neg kt test.1 ku pass ih ji jh ah bi cj lift mate
  obtain ⟨iffArea,carry,_⟩ := decision _ kt _ _ _ qa qb qc ah bi cj
  refine ⟨moves,both,selected,ko,lo,apart,also,no,iffArea,?_,⟨?_,?_⟩⟩
  · intro areaT
    obtain ⟨ab,bc,ca,_⟩ := carry areaT
    exact ⟨ab,bc,ca⟩
  · have different : ¬ SameRow Q y z := by
      intro yz
      have sy := dual.1.respects am_refl ((hs_point_rows w kc lp z y).2.mp (am_rev yz)) xz
      obtain ⟨i,yi,_⟩ := ap_total w y e
      have fy := (first y i).mpr yi
      have ai := fr _ _ _ _ xy hf.2.2 fy
      have bi := fs _ _ _ _ sy hf.2.2 fy
      have av := am_congr w (am_one_right w (ad_axis w ai)) ai am_refl am_refl
      have bv := am_congr w bi (am_one_right w ph.1) am_refl am_refl
      exact (particle_factor_six w ph).2.2.2.1 (am_trans av bv)
    exact particle_covariance_necessary w kc lp two three kt pass pu pv pw ah bi cj
      formula xy xz back different
  intro areaT
  exact particle_covariance_recover w kc lp two three kt ku pass areaT
    qa qb qc ah bi cj formula

#print axioms particle_covariance_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
