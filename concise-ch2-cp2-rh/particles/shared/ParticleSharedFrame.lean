import ParticleSharedSix
import ParticleSharedCases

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

/-- Prove the joint action tests for every exact triple in the frame. -/
theorem particle_shared_frame (w : rw_marked Q e o f M D₀ P)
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
      let cycle := fun (H' I' J' : X → X → Prop) =>
        PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
        SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
      let read := fun (H' I' J' : X → X → Prop) =>
        TableAction K (AreaOutput Q e o f H') ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
      let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
      let apart := fun (H' I' : X → X → Prop) =>
        (∀ D', ¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o G' D' x)) ∧
        (¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o F' I' x)) ∧
        (¬ ∀ x, Equivalent (OuterReading Q e o G' H' x) (OuterReading Q e o G' I' x))
      let live := fun (H' : X → X → Prop) =>
        PowerSpace Q e o K r H' ∧ (∃ i, H' e i ∧ ¬ SameRow Q i o) ∧
        ∃ j, CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e
      let carries := fun (T' U' H' V' C' : X → X → Prop) =>
        ∀ x u y v, T' x u → T' y v → ∀ z,
          OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
      let fixed := fun (T' : X → X → Prop) => ∃ s, hs_cube Q e o s e ∧ Equivalent T' (am_mul Q e o s)
      let mirror := fun (H' C' : X → X → Prop) =>
        ∃ i k, H' e i ∧ C' e k ∧ am_star Q e o i k
      let sameCube := fun (H' C' : X → X → Prop) =>
        ∃ i k q, H' e i ∧ C' e k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
      let closes := fun (H' : X → X → Prop) =>
        ∃ i k q, H' e i ∧ am_star Q e o i k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
      let lands := fun (T' H' I' J' U' A' V' : X → X → Prop) =>
        carries T' U' A' V' H' ∨ carries T' U' A' V' I' ∨ carries T' U' A' V' J'
      let stays := fun (T' H' I' J' A' : X → X → Prop) =>
        (lands T' H' I' J' F' A' F' ∨ lands T' H' I' J' F' A' G') ∧
        (lands T' H' I' J' G' A' F' ∨ lands T' H' I' J' G' A' G')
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
      (∀ T' H' I' C' D' U', TableAction K T' → exactGraph H' → exactGraph I' →
        exactGraph C' → exactGraph D' → PowerSpace Q e o K e U' →
        ¬ (carries T' F' H' U' C' ∧ carries T' G' I' U' D')) ∧
      (∀ H' I' J', cycle H' I' J' → read H' I' J' →
        (∀ C', exactGraph C' → (sameCube H' C' ↔
          Equivalent H' C' ∨ Equivalent I' C' ∨ Equivalent J' C')) ∧
        (closes H' ↔ mirror H' H' ∨ mirror H' I' ∨ mirror H' J')) ∧
      (∀ H' I' J' A' B' C', cycle H' I' J' → read H' I' J' →
        cycle A' B' C' → read A' B' C' →
        (Equivalent H' A' → Equivalent I' B' ∧ Equivalent J' C') ∧
        (mirror H' A' → mirror I' C' ∧ mirror J' B')) ∧
      (∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ mirror H' H' ∧ closes H') ∧
      (∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ ¬ closes H') ∧
      ∃ W', TableAction K W' ∧ TableAction L W' ∧ W' e f ∧ W' f e ∧
      (∀ x y, W' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b)) ∧
      (∀ s, hs_cube Q e o s e →
        TableAction K (am_mul Q e o s) ∧ TableAction L (am_mul Q e o s) ∧
        TableAction K (Chain W' (am_mul Q e o s)) ∧ TableAction L (Chain W' (am_mul Q e o s)) ∧
        Equivalent (Chain (Reverse W') (Chain W' (am_mul Q e o s))) (am_mul Q e o s)) ∧
      (∀ H', exactGraph H' → live H' ∧ (∃ U', exactGraph U' ∧ SectionMove W' H' U') ∧
        ∀ C', exactGraph C' → (SectionMove W' H' C' ↔ mirror H' C')) ∧
      (∀ T' H' C' D', TableAction K T' → exactGraph H' → exactGraph C' → exactGraph D' →
        (carries T' F' H' F' C' ∧ carries T' G' H' G' D' ↔
          fixed T' ∧ Equivalent H' C' ∧ Equivalent H' D')) ∧
      (∀ T' H' C' D', TableAction K T' → exactGraph H' → exactGraph C' → exactGraph D' →
        (carries T' F' H' G' C' ∧ carries T' G' H' F' D' ↔
          fixed (Chain (Reverse W') T') ∧ mirror H' C' ∧ mirror H' D')) ∧
      (∀ T' H' I' J', TableAction K T' → cycle H' I' J' → read H' I' J' →
        (stays T' H' I' J' H' ∧ stays T' H' I' J' I' ∧ stays T' H' I' J' J' ↔
          fixed T' ∨ (fixed (Chain (Reverse W') T') ∧ closes H'))) := by
  obtain ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,low,high,_,_,
    witness,_,_,equation,image,rotate,six⟩ :=
    particle_mean_frame w kc lp two three four neg opp ph phaseGap norm tp tl rl gap roots
      td dp dl' aa bb mn mm nn prod me ne diff
  have means := particle_cyclic_mean w kc lp two three neg test.1 dual.1 back xy xz
  have mixed := particle_cyclic_mixed w two three neg mn row left right means.1
  obtain ⟨_,_,_,_,_,_,_,W',kw,lw,ef,fe,swap⟩ :=
    particle_primitive_swap w kc lp (particle_primitive_basis w) first second
  have reflect := particle_shared_mirror w kc two three first second mixed fe swap Z R' equation image
  have direct := particle_shared_direct w kc lp two three first second hf.1 hg.1 hf.2.2 hg.2.2
    means.1 means.2.2.2.1 (fun H' ph' => (low H' ph').1.1) (fun H' ph' => (high H' ph').1.1) Z
  have both := particle_shared_pair kw swap Q e o f r t x y z Z R' reflect direct
  have ab := (particle_factor_six w ph).1
  have star := ac_star_product w ab ab aa bb
  obtain ⟨yes,no⟩ := particle_shared_cases w kc two three neg R' Z x y z equation image witness
  refine ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,low,high,?_⟩
  intro cycle read exactGraph apart live carries fixed mirror sameCube closes lands stays
  have clash :
      (∀ T' H' I' C' D' U', TableAction K T' → exactGraph H' → exactGraph I' →
        exactGraph C' → exactGraph D' → PowerSpace Q e o K e U' →
        ¬ (carries T' F' H' U' C' ∧ carries T' G' I' U' D')) := by
    intro T' H' I' C' D' U' kt hH hI _ hD pu
    obtain ⟨_,⟨i,ei,ni⟩,_⟩ := (reflect H' hH).1
    obtain ⟨pd,⟨j,ej,nj⟩,_⟩ := (reflect D' hD).1
    exact particle_shared_clash w kc two three first second kt pu (reflect I' hI).1.1 pd ei ni ej nj
  have cubes := particle_shared_orbit w kc two three roots mm R' F' G' equation image rotate six
  have order := particle_shared_order w kc two three test.1 star prod F' G' six
  have all := particle_shared_six hf.1 hg.1 L f r R' W' rotate clash cubes order both.1 both.2
  exact ⟨witness,equation,image,rotate,six,clash,cubes,order,yes,no,
    W',kw,lw,ef,fe,swap,particle_shared_actions w kc lp two three kw lw,reflect,both.1,both.2,all⟩

#print axioms particle_shared_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
