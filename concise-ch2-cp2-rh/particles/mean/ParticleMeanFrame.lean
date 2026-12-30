import ParticleMeanCompare
import ParticleMeanGraph
import ParticleMeanSix
import ParticleMeanRotate
import ParticleMeanWitness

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

/-- Obtain every intermediate premise from the earlier results in this frame. -/
theorem particle_mean_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (phaseGap : IntrinsicSum Q b Z a) (norm : NormAt Q e o Z t) (tp : am_mul Q e o t p r) (tl : am_mul Q e o t l g)
    (rl : Aligned Q e l) (gap : IntrinsicSum Q e l p)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (td : am_mul Q e o t d e) (dp : IntrinsicSum Q d p e) (dl' : IntrinsicSum Q d l o)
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
      (∀ H' I' d, PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
        ColumnPair Q e o K r H' H' d → ¬ SameRow Q d o →
        (¬ ∀ a, Equivalent (OuterReading Q e o F' H' a) (OuterReading Q e o G' I' a)) ∧
        (ColumnPair Q e o K r I' H' o →
          (¬ ∀ a, Equivalent (OuterReading Q e o F' H' a) (OuterReading Q e o F' I' a)) ∧
          (¬ ∀ a, Equivalent (OuterReading Q e o G' H' a) (OuterReading Q e o G' I' a)))) ∧
      let scale := fun (d : X) (H' : X → X → Prop) => SectionScale Q e o d H'
      let cycle := fun (H' I' J' : X → X → Prop) =>
        PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
        SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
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
      let valid := fun H' : X → X → Prop =>
        PowerSpace Q e o K r H' ∧ (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
          ∃ D', PowerSpace Q e o K r D' ∧
          ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
            AreaOutput Q e o f D' x p) ∧
        (∃ s, Aligned Q e s ∧
          TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))
      let read := fun (H' I' J' : X → X → Prop) =>
        TableAction K (AreaOutput Q e o f H') ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
      let apart := fun (H' I' : X → X → Prop) =>
        (∀ D', ¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o G' D' x)) ∧
        (¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o F' I' x)) ∧
        (¬ ∀ x, Equivalent (OuterReading Q e o G' H' x) (OuterReading Q e o G' I' x))
      (∀ H', PowerSpace Q e o K r H' → ∃ I' J', cycle H' I' J') ∧
      (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧
        ¬ SameRow Q i k) ∧
      (∀ H' I' J', cycle H' I' J' →
        (valid H' ↔ ∃ v, Aligned Q e v ∧ passes (scale v H')) ∧
        (valid H' ↔ ∃ u, Aligned Q e u ∧ read (scale u H') (scale u I') (scale u J')) ∧
        (read H' I' J' ↔ valid H' ∧ ∃ j, CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e) ∧
        (valid H' → ∃ j v, Aligned Q e j ∧ ¬ SameRow Q j o ∧ Aligned Q e v ∧ ¬ SameRow Q v o ∧
          am_mul Q e o v j e ∧ (∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j) ∧
          (∀ b, Aligned Q e b → (CyclicMean Q e o t x y z (scale b H') e ↔ SameRow Q b v)) ∧
          passes (scale v H') ∧
          ∃ s u, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
            Aligned Q e u ∧ ¬ SameRow Q u o ∧ am_mul Q e o s v u ∧ am_mul Q e o u j s ∧
            TableAction K (maps u H') ∧ TableAction L (maps u H') ∧
            Equivalent (maps u H') (maps s (scale v H')) ∧
            am_mul Q e o s s l ∧ NormAt Q e o s d ∧ mix s (scale v H') ∧
            ∀ q, Aligned Q e q → ¬ SameRow Q q o →
            (returns q H' I' J' ↔ SameRow Q q u) ∧
            (returns q I' J' H' ↔ SameRow Q q u) ∧
            (returns q J' H' I' ↔ SameRow Q q u))) ∧
      (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔ passes (scale Z H'))) ∧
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
          apart H' I' ∧ apart I' J' ∧ apart J' H') := by
  obtain ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,low,high,apart,ex,all⟩ :=
    particle_rephase_frame w kc lp two three four neg opp ph phaseGap norm tp tl rl gap roots
      td dp dl' aa bb mn mm nn prod me ne diff
  have means := particle_cyclic_mean w kc lp two three neg test.1 dual.1 back xy xz
  have mixed := particle_cyclic_mixed w two three neg mn row left right means.1
  have unique := particle_cyclic_unique w kc two three neg mn mm nn prod td row left right
  have bx := particle_line_unit_product w kc two three pb.1 fg hf.2.2 hg.2.2
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  have area : ∀ x y u v i, R' x u → R' y v → wa Q e f o x y i → wa Q e f o u v i :=
    fun _ _ _ _ _ => particle_closure_area w first second fr gr ph.2.2
  have nm : ¬ SameRow Q m o := fun mo => am_one_live w ((am_zero w prod).mpr (.inl mo))
  obtain ⟨T',exchange⟩ := ex
  obtain ⟨_,_,_,ep,graphs,unequal,_,old⟩ := all T' exchange
  obtain ⟨W',i,k',hit,ei,fk,different,_⟩ := unequal
  have rz : Aligned Q e Z := by
    obtain ⟨_,star,_⟩ := norm
    exact am_star_axis w star
  have nz : ¬ SameRow Q Z o := fun zo => am_one_live w
    ((am_zero w td).mpr (.inl ((norm_zero w norm).mpr zo)))
  refine ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,low,high,apart,?_⟩
  intro scale cycle passes maps weights returns valid read separate
  have cycles : ∀ H', PowerSpace Q e o K r H' → ∃ I' J', cycle H' I' J' := by
    intro H' ph'
    obtain ⟨I',pi,move⟩ := particle_space_pull (particle_power_space w kc lp r) test.1 cl ph'
    have ih : SectionMove R' I' H' := fun {_ _} uv s => move _ _ s uv
    obtain ⟨j,rj,unit⟩ := means.1 H' ph'
    obtain ⟨_,tj,_⟩ := am_total w rt j
    obtain ⟨J',pj,ji,hj,_⟩ := particle_tripod_sum w kc lp two three neg test.1 dual.1 cl back xy xz
      unique pb bx ((test.2.1 xy e).mp bx) ((dual.2.1 xz e).mp bx) ph' pi
      ((unit j).mpr am_refl) tj (am_closed w tj rj) ih
    exact ⟨I',J',ph',pi,pj,ih,ji,hj⟩
  have adjust := particle_mean_normalize w kc lp two three neg mn first second test.1 ph.2.2 fr gr aa bb
    mixed means.1 means.2.2.2.1
  have turn := particle_mean_turn w kc lp two three old
  have compare := particle_mean_compare w kc lp two three means.1 means.2.2.2.1 adjust turn
  have fixed := particle_mean_exact w kc lp two three rz means.2.2.2.1 compare
  have law' := particle_mean_equation w kc lp ph phaseGap norm rz nz means.1 means.2.2.2.1 ep fixed
  exact ⟨cycles,particle_mean_witness w kc lp cycles old ⟨W',i,k',hit,ei,fk,different⟩,
    compare,fixed,law',particle_mean_graph w kc two three norm rz nz test.1 mixed cycles graphs fixed law',
    particle_mean_rotate w kc lp two three test.1 dual.1 inv area compare,
    particle_mean_six w kc two three first second test.1 ph.2.2 fr gr aa bb nm me
      (fun H' ph' => (low H' ph').2) (fun H' ph' => (high H' ph').2) law'⟩

#print axioms particle_mean_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
