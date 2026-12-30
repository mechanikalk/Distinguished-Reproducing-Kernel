import ParticleRephaseJoint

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

/-- Obtain every intermediate premise from the earlier results in this frame. -/
theorem particle_rephase_frame (w : rw_marked Q e o f M D₀ P)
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
      let exchange := fun T' : X → X → Prop =>
        TableAction K T' ∧ TableAction L T' ∧ T' e f ∧ T' f e ∧
        ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b)
      (∃ T', exchange T') ∧ ∀ T', exchange T' →
        (∀ H' a, PowerSpace Q e o K r H' → ∃ p, AreaOutput Q e o f H' a p ∧
            ∀ q, AreaOutput Q e o f H' a q → SameRow Q q p) ∧
          (∀ H', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
              ∃ I' J', PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
                SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J') ∧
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
        (∀ H', passes H' ↔ PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
          ∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
          IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e) ∧
        (∀ i, (∃ n, NormAt Q e o i n ∧ am_mul Q e o r n e) ↔
          ∃ H', passes H' ∧ H' e i ∧ ∀ I', passes I' → I' e i → Equivalent H' I') ∧
        (∃ H' i k, passes H' ∧ H' e i ∧ H' f k ∧ ¬ SameRow Q i k ∧ ¬ SectionMove T' H' H') ∧
        (∀ H' C', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
          CyclicAxis Q e o r t K x y z R' T' C' →
          (passes H' ↔ ∃ a b U', am_star Q e o a b ∧ am_mul Q e o a b e ∧
          TableAction K U' ∧ TableAction L U' ∧ MotionGain Q e o U' F' a ∧
          MotionGain Q e o U' G' b ∧ SectionMove U' H' C')) ∧
        (∀ H', passes H' →
          ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
            TableAction K (maps s H') ∧ TableAction L (maps s H') ∧
            am_mul Q e o s s l ∧ NormAt Q e o s d ∧ mix s H' ∧
            ∀ I' J', PowerSpace Q e o K r I' → PowerSpace Q e o K r J' →
          SectionMove R' I' H' → SectionMove R' J' I' → SectionMove R' H' J' →
              ∀ u, Aligned Q e u → ¬ SameRow Q u o →
                (returns u H' I' J' ↔ SameRow Q u s) ∧
                (returns u I' J' H' ↔ SameRow Q u s) ∧
                (returns u J' H' I' ↔ SameRow Q u s)) := by
  obtain ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,low,high,apart,ex,all⟩ :=
    particle_turns_frame w kc lp two three four neg opp ph phaseGap norm tp tl rl gap roots
      td dp dl' aa bb mn mm nn prod me ne diff
  have cycle := particle_cyclic_mean w kc lp two three neg test.1 dual.1 back xy xz
  have mixed := particle_cyclic_mixed w two three neg mn row left right cycle.1
  have np : ¬ SameRow Q p o := fun po => ri_two_live w two ((am_zero w tp).mpr (.inr po))
  refine ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,low,high,apart,ex,?_⟩
  intro T' exchange
  have old := all T' exchange
  refine ⟨old.1.1,old.1.2.1,old.2.1,?_⟩
  have base : ∃ C', CyclicAxis Q e o r t K x y z R' T' C' := by
    obtain ⟨_,_,C',_,_,_,_,_,_,axis,_⟩ := old.2.1
    exact ⟨C',axis⟩
  have select : ∀ H', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
      SectionMove T' H' H' → (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) →
      CyclicAxis Q e o r t K x y z R' T' H' := by
    intro H' ph' mh fixed
    rintro ⟨I',pi,ih,closed⟩
    obtain ⟨B',J',_,pj,bh,jb,hj⟩ := old.1.2.1 H' ph' mh
    have ji : SectionMove R' J' I' := by
      intro u v uv k
      obtain ⟨l,vl⟩ := test.1.total v
      exact (jb uv k).trans ((bh vl k).trans (ih vl k).symm)
    exact (old.1.2.2 H' I' J' ph' mh fixed pi pj ih ji hj).1.mpr closed
  have seeds : ∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
      (∀ c, H' e c → ∃ u n, am_star Q e o c u ∧ IntrinsicSum Q c u o ∧
      am_mul Q e o c u n ∧ am_mul Q e o r n e) ∧
      (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
      ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))  := by
    intro H' axis
    have ph' := axis.1
    have mh := axis.2.1
    have fixed : SectionMove T' H' H' := axis.2.2.1
    obtain ⟨I',J',pi,pj,ih,ji,hj⟩ := old.1.2.1 H' ph' mh
    obtain ⟨eq,complete⟩ := old.1.2.2 H' I' J' ph' mh fixed pi pj ih ji hj
    obtain ⟨raw,_,_,s,rs,ns,sz,_,_,_,_,_,_,_,_,_,_,_,act,_⟩ := complete axis
    refine ⟨?_,⟨I',pi,ih,eq.mp axis⟩,s,rs,ns,sz,act.1⟩
    intro c ec
    obtain ⟨i,ri,fit⟩ := particle_tripod_form w kc two three mixed exchange.2.2.1 ph' mh fixed
    have ic := particle_section_single w kc two three ph'.1 (particle_tripod_ends w kc ph' fit).1 ec
    obtain ⟨u,eu,_⟩ := particle_area_total w kc two three ph' e
    obtain ⟨v,uv,_⟩ := particle_area_total w kc two three ph' u
    obtain ⟨d',ii,rd⟩ := (particle_area_scale w kc two three neg ph' ri fit).1
      ⟨u,v,eu,uv,raw.1 e u v eu uv⟩
    obtain ⟨q,cq,cq',n,cn,rn⟩ := (particle_area_root w (c:=c) two neg).mp
      ⟨d',am_move w ii ic ic am_refl,rd⟩
    exact ⟨q,n,cq,cq',cn,rn⟩
  refine particle_rephase_joint w kc lp two three ph phaseGap norm td dp dl' np neg
    pair first second test.1 fr gr mixed exchange.2.2.1 exchange.2.2.2.2 base select seeds ?_
  intro H' I' J' axis pi pj ih ji hj
  obtain ⟨_,_,_,s,rs,ns,sz,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,unique⟩ :=
    (old.1.2.2 H' I' J' axis.1 axis.2.1 axis.2.2.1 pi pj ih ji hj).2 axis
  exact ⟨s,rs,ns,sz,unique⟩

#print axioms particle_rephase_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
