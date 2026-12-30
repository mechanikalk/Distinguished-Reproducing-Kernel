import ParticleProbeRead
import ParticleProbeShift
import ParticleProbeMotion
import ParticleProbeRestore
import ParticleProbeMix
import ParticleProbeClassify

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

/-- Compare the census on every first slice with both critical gains,
    and distinguish simultaneous transport from a fixed reference. -/
theorem particle_probe_frame (w : rw_marked Q e o f M D₀ P)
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
    (prod : am_mul Q e o m n e) (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n)
    (apart : ¬ SameRow Q p l) :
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
      let cycle := fun (H' I' J' : X → X → Prop) =>
        PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
        SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
      let read := fun (H' I' J' : X → X → Prop) =>
        TableAction K (AreaOutput Q e o f H') ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
      let change := fun (T' R' U' : X → X → Prop) =>
        ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v)
      let measure := fun (F' R' S' : X → X → Prop) (Φ : X → X → X → Prop) (q : X) =>
        ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
          CensusGain Q e o K R' S' C' q
      let probe := measure F' R' S'
      let live := fun (Φ : X → X → X → Prop) => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
      let one := fun (Φ : X → X → X → Prop) (D' : X → X → Prop) =>
        ∃ H', PowerSpace Q e o K r H' ∧ (∀ x, Equivalent (Φ x) (OuterReading Q e o D' H' x)) ∧
          ∀ J', PowerSpace Q e o K r J' →
            (∀ x, Equivalent (Φ x) (OuterReading Q e o D' J' x)) → Equivalent H' J'
      let moved := fun (T' U' V' W' Z' : X → X → Prop) =>
        TableAction K U' ∧ TableAction L U' ∧ TableAction K V' ∧ TableAction L V' ∧
        change T' R' U' ∧ change T' S' V' ∧
        (∀ u v, U' u v ↔ V' v u) ∧
        (∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x) ∧
        PairResolution Q e o W' Z' ∧ PowerSpace Q e o K e W' ∧ PowerSpace Q e o K e Z' ∧
        SectionMove T' W' F' ∧ SectionMove T' Z' G' ∧
        MotionGain Q e o U' W' a ∧ MotionGain Q e o U' Z' b
      ¬ Equivalent R' S' ∧
      (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧
        ¬ SameRow Q i k) ∧
      (∀ Φ, Coupling Q e o t K Φ → live Φ →
        (∀ q, probe Φ q ↔
          (SameRow Q q l ∧ ∀ y, Φ f y o) ∨ (SameRow Q q p ∧ ∀ y, Φ e y o)) ∧
        (probe Φ l ↔ one Φ F') ∧ (probe Φ p ↔ one Φ G') ∧
        (probe Φ l ↔ ∀ y, MotionGain Q e o R' (fun x z => Φ x y z) a) ∧
        (probe Φ p ↔ ∀ y, MotionGain Q e o R' (fun x z => Φ x y z) b) ∧
        (∀ q u, probe Φ q → probe Φ u → SameRow Q q u)) ∧
      (∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ →
        (∀ x y, R' x y → ∀ z, Φ y x z ↔ Ψ y x z) →
        (∀ x y, S' x y → ∀ z, Φ y x z ↔ Ψ y x z) →
        ∀ x, Equivalent (Φ x) (Ψ x)) ∧
      (∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ → live Φ → live Ψ →
        (∀ x z, Φ x x z ↔ Ψ x x z) → ∀ q, probe Φ q → probe Ψ q →
          ∀ x, Equivalent (Φ x) (Ψ x)) ∧
      (∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
        Coupling Q e o t K (OuterReading Q e o F' H') ∧ live (OuterReading Q e o F' H') ∧
        Coupling Q e o t K (OuterReading Q e o G' H') ∧ live (OuterReading Q e o G' H') ∧
        (∀ q, probe (OuterReading Q e o F' H') q ↔ SameRow Q q l) ∧
        (∀ q, probe (OuterReading Q e o G' H') q ↔ SameRow Q q p)) ∧
      (∃ Φ Ψ, Coupling Q e o t K Φ ∧ Coupling Q e o t K Ψ ∧ live Φ ∧ live Ψ ∧
        (∀ x z, Φ x x z ↔ Ψ x x z) ∧ Φ x x e ∧ Ψ x x e ∧
        Φ e x e ∧ ¬ Ψ e x e ∧ Ψ f x e ∧ ¬ Φ f x e ∧ probe Φ l ∧ probe Ψ p) ∧
      (∀ T', TableAction K T' →
        (∃ U' V' W' Z', moved T' U' V' W' Z') ∧
        ∀ U' V' W' Z', moved T' U' V' W' Z' →
          (W' f o ↔ Equivalent U' R') ∧ (W' e o ↔ Equivalent U' S') ∧
          (Z' f o ↔ Equivalent U' S') ∧ (Z' e o ↔ Equivalent U' R') ∧
          (∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
            Coupling Q e o t K (OuterReading Q e o W' H') ∧ live (OuterReading Q e o W' H') ∧
            Coupling Q e o t K (OuterReading Q e o Z' H') ∧ live (OuterReading Q e o Z' H') ∧
            (∀ q, probe (OuterReading Q e o W' H') q ↔
              (SameRow Q q l ∧ Equivalent U' R') ∨ (SameRow Q q p ∧ Equivalent U' S')) ∧
            (∀ q, probe (OuterReading Q e o Z' H') q ↔
              (SameRow Q q l ∧ Equivalent U' S') ∨ (SameRow Q q p ∧ Equivalent U' R'))) ∧
          ∀ D', PowerSpace Q e o K r D' → (∃ x z, D' x z ∧ ¬ SameRow Q z o) →
            ∃ H', PowerSpace Q e o K r H' ∧ SectionMove T' D' H' ∧
              (∀ x y u v, T' x u → T' y v → ∀ z,
                (OuterReading Q e o W' D' x y z ↔ OuterReading Q e o F' H' u v z) ∧
                (OuterReading Q e o Z' D' x y z ↔ OuterReading Q e o G' H' u v z)) ∧
              (∀ q, measure W' U' V' (OuterReading Q e o W' D') q ↔ SameRow Q q l) ∧
              (∀ q, measure W' U' V' (OuterReading Q e o Z' D') q ↔ SameRow Q q p)) ∧
      (∃ T' U' V' W' Z', TableAction K T' ∧ moved T' U' V' W' Z' ∧ Equivalent U' R') ∧
      (∃ T' U' V' W' Z', TableAction K T' ∧ moved T' U' V' W' Z' ∧ Equivalent U' S') ∧
      ∀ H' I' J', cycle H' I' J' → read H' I' J' →
        ∃ U' V' W' Z', moved (AreaOutput Q e o f H') U' V' W' Z' ∧
          ¬ Equivalent U' R' ∧ ¬ Equivalent U' S' ∧
          (∃ i j k b c s, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e ∧
            W' e j ∧ Z' e b ∧ W' f c ∧ Z' f s ∧ IntrinsicSum Q j s o ∧
            (∃ u, am_mul Q e o r i u ∧ IntrinsicSum Q u b o) ∧ am_mul Q e o r k c ∧
            ¬ W' e o ∧ ¬ Z' e o) ∧
          ∀ D', PowerSpace Q e o K r D' → (∃ y z, D' y z ∧ ¬ SameRow Q z o) →
            (¬ ∃ q, probe (OuterReading Q e o W' D') q) ∧
            (¬ ∃ q, probe (OuterReading Q e o Z' D') q) ∧
            (∀ q, measure W' U' V' (OuterReading Q e o W' D') q ↔ SameRow Q q l) ∧
            (∀ q, measure W' U' V' (OuterReading Q e o Z' D') q ↔ SameRow Q q p) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,actions⟩ :=
    particle_coupling_basis w kc lp two three four neg opp ph tp tl rl gap roots
  have select := particle_coupling_select w kc two three mm prod me ne diff actions
  obtain ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mid,allowed,law,_,_,
    witness,equation,_,_,_,general⟩ :=
    particle_covariance_frame w kc lp two three four neg opp ph phaseGap norm tp tl rl gap roots
      td dp dl' sum aa bb mn mm nn prod me ne diff
  refine ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mid,allowed,law,?_⟩
  intro cycle read change measure probe live one moved
  have ax := particle_line_unit_product w kc two three pa.1 ff hf.2.2 hf.2.2
  have bx := particle_line_unit_product w kc two three pb.1 fg hf.2.2 hg.2.2
  have ar := particle_trace_gain_add w
    (particle_trace_gain_product w kc two three hf.1.1 hf.1.1 ff fr fr aa)
    (particle_trace_gain_product w kc two three hf.1.1 hf.1.1 ff fs fs bb) mn
  have br := (particle_joint_peak w kc lp two three neg opp test.1 dual.1 back inv).1 B' pb.1
  have ng : ¬ SameRow Q g r := fun same =>
    (particle_trace_distinct w two three neg opp).1 (am_rev same)
  have checked : ∀ Φ, Coupling Q e o t K Φ → live Φ →
      ∀ q, probe Φ q ↔
        (SameRow Q q l ∧ ∀ y, Φ f y o) ∨ (SameRow Q q p ∧ ∀ y, Φ e y o) :=
    fun _ c active => particle_probe_classify w kc lp two three four neg tl tp test.1 dual.1 ng
      select first second hf.1 ff fg pa pb ax bx ar (br.mpr test.2.1) apart c active
  obtain ⟨cases,unique,rows,collision⟩ :=
    particle_probe_read w kc lp two three four select first second hf.1 hg.1 hf.2.1 hg.2.1
      hf.2.2 hg.2.2 pa pb ff fg ph test.1 fr gr apart checked
  have shifted : ∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ →
      (∀ x y, R' x y → ∀ z, Φ y x z ↔ Ψ y x z) →
      (∀ x y, S' x y → ∀ z, Φ y x z ↔ Ψ y x z) → ∀ x, Equivalent (Φ x) (Ψ x) :=
    fun _ _ c d => particle_probe_shift w kc lp two three four select first second hf.2.1 hg.2.1
      hf.1 hg.1 ph test.1 dual.1 fr gr back c d
  have all : (∀ T', TableAction K T' →
      (∃ U' V' W' Z', moved T' U' V' W' Z') ∧
      ∀ U' V' W' Z', moved T' U' V' W' Z' →
        (W' f o ↔ Equivalent U' R') ∧ (W' e o ↔ Equivalent U' S') ∧
        (Z' f o ↔ Equivalent U' S') ∧ (Z' e o ↔ Equivalent U' R') ∧
        (∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
          Coupling Q e o t K (OuterReading Q e o W' H') ∧ live (OuterReading Q e o W' H') ∧
          Coupling Q e o t K (OuterReading Q e o Z' H') ∧ live (OuterReading Q e o Z' H') ∧
          (∀ q, probe (OuterReading Q e o W' H') q ↔
            (SameRow Q q l ∧ Equivalent U' R') ∨ (SameRow Q q p ∧ Equivalent U' S')) ∧
          (∀ q, probe (OuterReading Q e o Z' H') q ↔
            (SameRow Q q l ∧ Equivalent U' S') ∨ (SameRow Q q p ∧ Equivalent U' R'))) ∧
        ∀ D', PowerSpace Q e o K r D' → (∃ x z, D' x z ∧ ¬ SameRow Q z o) →
          ∃ H', PowerSpace Q e o K r H' ∧ SectionMove T' D' H' ∧
            (∀ x y u v, T' x u → T' y v → ∀ z,
              (OuterReading Q e o W' D' x y z ↔ OuterReading Q e o F' H' u v z) ∧
              (OuterReading Q e o Z' D' x y z ↔ OuterReading Q e o G' H' u v z)) ∧
            (∀ q, measure W' U' V' (OuterReading Q e o W' D') q ↔ SameRow Q q l) ∧
            (∀ q, measure W' U' V' (OuterReading Q e o Z' D') q ↔ SameRow Q q p)) := by
    intro T' kt
    constructor
    · obtain ⟨U',V',ku,lu,kv,lv,pass,other,_,_,inverse,add,_,weights,_⟩ := general T' kt
      obtain ⟨W',Z',_,_,resolve,pw,pz,_,_,wf,zg,_,_,_,_,wu,zu,_⟩ := weights
      exact ⟨U',V',W',Z',ku,lu,kv,lv,pass,other,inverse,add,resolve,pw,pz,wf,zg,wu,zu⟩
    rintro U' V' W' Z' ⟨ku,_,_,_,pass,other,_,_,resolve,pw,pz,wf,zg,wu,zu⟩
    obtain ⟨af,ae,bf,be,classify⟩ := particle_probe_motion w kc lp two three select
      first second hf.1 hg.1 ph test.1 dual.1 fr gr fs gs checked resolve pw pz ku wu zu
    refine ⟨af,ae,bf,be,classify,?_⟩
    apply particle_probe_restore w kc lp kt pass other wf zg
    intro H' power active
    exact (rows H' power active).2.2.2.2
  refine ⟨?_,witness,cases,shifted,unique,rows,collision,all,?_,?_,?_⟩
  · intro same
    obtain ⟨i,yi,_⟩ := ap_total w y e
    have fy := (first y i).mpr yi
    have ai := fr _ _ _ _ xy hf.2.2 fy
    have bi := fs _ _ _ _ ((same _ _).mp xy) hf.2.2 fy
    exact (particle_factor_six w ph).2.2.2.1 (particle_action_cancel w (am_one_live w) ai bi)
  · obtain ⟨U',V',W',Z',moving⟩ := (all _ test.1).1
    refine ⟨R',U',V',W',Z',test.1,moving,((all _ test.1).2 _ _ _ _ moving).1.mp ?_⟩
    obtain ⟨v,fv⟩ := test.1.total f
    have fo := (first f o).mpr (ap_swap w (particle_primitive_basis w).2.2.2 am_star_zero)
    obtain ⟨c,vc,_⟩ := ap_total w v e
    have fc := (first _ _).mpr vc
    have co := (am_zero w (fr f v o c fv fo fc)).mpr (.inr am_refl)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,wf,_⟩ := moving
    exact (wf fv o).mpr (particle_section_rows w kc hf.1.1 fc co)
  · obtain ⟨_,_,_,_,_,_,_,T',kt,_,ef,_⟩ :=
      particle_primitive_swap w kc lp (particle_primitive_basis w) first second
    obtain ⟨U',V',W',Z',moving⟩ := (all _ kt).1
    refine ⟨T',U',V',W',Z',kt,moving,((all _ kt).2 _ _ _ _ moving).2.1.mp ?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,wf,_⟩ := moving
    exact (wf ef o).mpr ((first f o).mpr (ap_swap w (particle_primitive_basis w).2.2.2 am_star_zero))
  intro H' I' J' orbit hit
  obtain ⟨i,j,k,ei,fk,mean,jz,_,length⟩ := (equation _ _ _ orbit).mp hit
  have mixed := particle_cyclic_mixed w two three neg mn row left right
    (particle_cyclic_mean w kc lp two three neg test.1 dual.1 back xy xz).1
  have fit := particle_shared_fit w kc two three mixed orbit.1 ei fk mean
  obtain ⟨U',V',W',Z',moving⟩ := (all _ hit.1).1
  obtain ⟨_,we,_,ze,fixed,carry⟩ := (all _ hit.1).2 _ _ _ _ moving
  have copy := moving
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,wf,zg,_⟩ := copy
  obtain ⟨i',j',k',b',c',s',hi,hk,avg,scale,ew,ez,fw,fz,js,twice,rc,nw,nz⟩ :=
    particle_probe_mix w kc two three first second orbit.1 ei fk mean jz length fit wf zg
  have nr : ¬ Equivalent U' R' := fun eq => nz (ze.mpr eq)
  have ns : ¬ Equivalent U' S' := fun eq => nw (we.mpr eq)
  refine ⟨U',V',W',Z',moving,nr,ns,
    ⟨i',j',k',b',c',s',hi,hk,avg,scale,ew,ez,fw,fz,js,twice,rc,nw,nz⟩,?_⟩
  intro D' power active
  obtain ⟨_,_,_,_,wf',zg'⟩ := fixed D' power active
  obtain ⟨_,_,_,_,restW,restZ⟩ := carry D' power active
  refine ⟨?_,?_,restW,restZ⟩
  · rintro ⟨q,value⟩
    rcases (wf' q).mp value with ⟨_,eq⟩|⟨_,eq⟩
    · exact nr eq
    exact ns eq
  rintro ⟨q,value⟩
  rcases (zg' q).mp value with ⟨_,eq⟩|⟨_,eq⟩
  · exact ns eq
  exact nr eq

#print axioms particle_probe_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
