import ParticleTogetherBlock
import ParticleTogetherWitness
import ParticleTogetherFamilies
import ParticleTogetherSelect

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

/-- All tests are made in the same recovered frame and for every
    exact cycle. The two scalar candidates are quantified separately. -/
theorem particle_together_frame (w : rw_marked Q e o f M D₀ P)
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
      let measure := fun (F' R' S' : X → X → Prop) (Φ : X → X → X → Prop) (q : X) =>
        ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
          CensusGain Q e o K R' S' C' q
      let probe := measure F' R' S'
      let live := fun (Φ : X → X → X → Prop) => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
      (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧ ¬ SameRow Q i k) ∧
      (∀ Φ, Coupling Q e o t K Φ →
        (CoupledTrace Q e o R' S' Φ e ↔ Φ e e o ∧ Φ f f o)) ∧
      (∀ Φ T', Coupling Q e o t K Φ → TableAction K T' →
        ∃ Ψ, Coupling Q e o t K Ψ ∧ CouplingMove T' Ψ Φ ∧
          ∀ Θ, CouplingMove T' Θ Φ → ∀ x, Equivalent (Ψ x) (Θ x)) ∧
      (∀ T', TableAction K T' →
        (∀ u v, T' e u → T' f v → ¬ F' u o ∧ ¬ G' u o ∧ ¬ F' v o ∧ ¬ G' v o) →
        ∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ → CouplingMove T' Ψ Φ →
          (CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e ↔ ∀ x, Φ x x o)) ∧
      (∀ H' I' J', cycle H' I' J' → read H' I' J' →
        (∀ u v, AreaOutput Q e o f H' e u → AreaOutput Q e o f H' f v →
          ¬ F' u o ∧ ¬ G' u o ∧ ¬ F' v o ∧ ¬ G' v o) ∧
        ∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ →
          CouplingMove (AreaOutput Q e o f H') Ψ Φ →
          (CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e ↔ ∀ x, Φ x x o) ∧
          ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) →
            (∀ q s, CoupledTrace Q e o R' S' Φ q ∧ CoupledTrace Q e o R' S' Ψ s ↔
              SameRow Q q e ∧ SameRow Q s e ∧ ∀ x, Φ x x o) ∧
            (∀ q, (CoupledTrace Q e o R' S' Φ q ∧
              ∀ U' Θ, TableAction K U' → Coupling Q e o t K Θ → CouplingMove U' Θ Φ →
                CoupledTrace Q e o R' S' Θ q) ↔ SameRow Q q e ∧ ∀ x, Φ x x o))) ∧
      (∀ Φ, Coupling Q e o t K Φ → live Φ →
        (((∃ q, CoupledTrace Q e o R' S' Φ q) ∧
          ∀ U' Θ, TableAction K U' → Coupling Q e o t K Θ → CouplingMove U' Θ Φ →
            ∃ s, CoupledTrace Q e o R' S' Θ s) ↔ ∀ x, Φ x x o)) ∧
      (∃ Φ Ψ, Coupling Q e o t K Φ ∧ Coupling Q e o t K Ψ ∧ live Φ ∧ live Ψ ∧
        (∀ x z, Φ x x z ↔ Ψ x x z) ∧ Φ x x e ∧ Ψ x x e ∧
        probe Φ l ∧ probe Ψ p ∧ CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e ∧
        ∀ H' I' J', cycle H' I' J' → read H' I' J' →
          let T' := AreaOutput Q e o f H'
          (∃ Θ, Coupling Q e o t K Θ ∧ CouplingMove T' Θ Φ ∧ ¬ CoupledTrace Q e o R' S' Θ e) ∧
          (∃ Θ, Coupling Q e o t K Θ ∧ CouplingMove T' Φ Θ ∧ ¬ CoupledTrace Q e o R' S' Θ e)) ∧
      (∀ Z', PowerSpace Q e o K e Z' → ∃ Φ, Coupling Q e o t K Φ ∧
        (∀ x, Φ x x o) ∧ AreaProduct Q e o f Φ Z' ∧
        ∀ Ψ, AreaProduct Q e o f Ψ Z' → ∀ x, Equivalent (Φ x) (Ψ x)) ∧
      (∃ s, Turn Q e o s) ∧
      (∀ s, Turn Q e o s → ∃ T', TableAction K T' ∧ TableAction L T' ∧ T' e e ∧ AxisPhase Q e o T' s) ∧
      (∀ Φ, Coupling Q e o t K Φ →
        ((∀ x, Φ x x o) ↔ ∃ Z', PowerSpace Q e o K e Z' ∧ AreaProduct Q e o f Φ Z' ∧
          ∀ W', PowerSpace Q e o K e W' → AreaProduct Q e o f Φ W' → Equivalent Z' W') ∧
        ((∀ x, Φ x x o) → live Φ →
          (∀ x, ¬ SameRow Q x o → ∃ y z, Φ x y z ∧ ¬ SameRow Q z o) ∧
          (∀ T' U' V' W', TableAction K T' →
            (∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v)) →
            (∀ x y u v, T' x u → T' y v → (V' x y ↔ S' u v)) →
            SectionMove T' W' F' → ¬ ∃ q, measure W' U' V' Φ q) ∧
          (∀ i, SectionOrder Q e o K i → (JointWeight Q e o K L i Φ ↔
            (SameRow Q i e ∧ JointWeight Q e o K L e Φ) ∨ (SameRow Q i r ∧ JointWeight Q e o K L r Φ))) ∧
          (∀ s T', Turn Q e o s → TableAction K T' → TableAction L T' → T' e e → AxisPhase Q e o T' s →
            ((∃ h, JointGain Q e o T' Φ h) ↔ JointWeight Q e o K L e Φ ∨ JointWeight Q e o K L r Φ)) ∧
          (¬ ∃ q, probe Φ q) ∧
          Coupling Q e o t K (OuterReading Q e o F' (Φ e)) ∧ live (OuterReading Q e o F' (Φ e)) ∧
          Coupling Q e o t K (OuterReading Q e o G' (Φ f)) ∧ live (OuterReading Q e o G' (Φ f)) ∧
          (∀ q, probe (OuterReading Q e o F' (Φ e)) q ↔ SameRow Q q l) ∧
          (∀ q, probe (OuterReading Q e o G' (Φ f)) q ↔ SameRow Q q p) ∧
          ∀ x y z, Φ x y z ↔ ∃ i j, OuterReading Q e o F' (Φ e) x y i ∧
            OuterReading Q e o G' (Φ f) x y j ∧ IntrinsicSum Q i j z)) ∧
      let line := fun i Φ Z' => Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧
        AreaProduct Q e o f Φ Z' ∧ live Φ ∧ JointWeight Q e o K L i Φ ∧
        ∀ Ψ, Coupling Q e o t K Ψ → (∀ x, Ψ x x o) → JointWeight Q e o K L i Ψ →
          ∃ d, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o d a b) ∧
            ∀ c, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o c a b) → SameRow Q c d
      (∃ Φ Ψ, line e Φ F' ∧ line r Ψ G' ∧ ¬ JointWeight Q e o K L r Φ ∧
        ¬ JointWeight Q e o K L e Ψ) ∧
      (∃ Φ, Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧ live Φ ∧
        ∀ s R', Turn Q e o s → TableAction K R' → TableAction L R' →
          R' e e → AxisPhase Q e o R' s → ¬ ∃ h, JointGain Q e o R' Φ h) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,actions⟩ :=
    particle_coupling_basis w kc lp two three four neg opp ph tp tl rl gap roots
  have select := particle_coupling_select w kc two three mm prod me ne diff actions
  obtain ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mid,allowed,law,_,witness,
    cases,_,_,outer,_,general,_,_,area⟩ :=
    particle_probe_frame w kc lp two three four neg opp ph phaseGap norm tp tl rl gap roots
      td dp dl' sum aa bb mn mm nn prod me ne diff apart
  refine ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mid,allowed,law,?_⟩
  intro cycle read measure probe live
  have ax := particle_line_unit_product w kc two three pa.1 ff hf.2.2 hf.2.2
  have once : ∀ Φ, Coupling Q e o t K Φ →
      (CoupledTrace Q e o R' S' Φ e ↔ Φ e e o ∧ Φ f f o) :=
    fun _ => particle_together_single w kc lp two three select first second neg opp ph
      test.1 dual.1 fr gr fs gs back
  have blocks : ∀ H' I' J', cycle H' I' J' → read H' I' J' →
        (∀ u v, AreaOutput Q e o f H' e u → AreaOutput Q e o f H' f v →
          ¬ F' u o ∧ ¬ G' u o ∧ ¬ F' v o ∧ ¬ G' v o) ∧
        ∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ →
          CouplingMove (AreaOutput Q e o f H') Ψ Φ →
          (CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e ↔ ∀ x, Φ x x o) ∧
          ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) →
            (∀ q s, CoupledTrace Q e o R' S' Φ q ∧ CoupledTrace Q e o R' S' Ψ s ↔
              SameRow Q q e ∧ SameRow Q s e ∧ ∀ x, Φ x x o) ∧
            (∀ q, (CoupledTrace Q e o R' S' Φ q ∧
              ∀ U' Θ, TableAction K U' → Coupling Q e o t K Θ → CouplingMove U' Θ Φ →
                CoupledTrace Q e o R' S' Θ q) ↔ SameRow Q q e ∧ ∀ x, Φ x x o)) := by
    intro H' I' J' orbit hit
    obtain ⟨U',V',W',Z',moving,nr,ns,_⟩ := area H' I' J' orbit hit
    obtain ⟨wf,we,zf,ze,_⟩ := (general _ hit.1).2 U' V' W' Z' moving
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,wf',zg',_⟩ := moving
    have mix : ∀ u v, AreaOutput Q e o f H' e u → AreaOutput Q e o f H' f v →
        ¬ F' u o ∧ ¬ G' u o ∧ ¬ F' v o ∧ ¬ G' v o := by
      intro u v eu fv
      exact ⟨fun z => ns (we.mp ((wf' eu o).mpr z)),fun z => nr (ze.mp ((zg' eu o).mpr z)),
        fun z => nr (wf.mp ((wf' fv o).mpr z)),fun z => ns (zf.mp ((zg' fv o).mpr z))⟩
    obtain ⟨pu,pv,pw,ih,ji,hj⟩ := orbit
    exact ⟨mix,particle_together_block w kc lp two three select first second neg test dual.1 inv
      ph.2.2 fr gr fs gs pu pv pw ih ji hj hit.1 hit.2 once mix⟩
  refine ⟨witness,once,fun _ _ c kt => particle_together_pull w kc lp select kt c,
    fun _ kt mix _ _ => particle_together_compare w kc lp two three select first second once kt mix,
    blocks,?_,?_,?_⟩
  · intro Φ c active
    obtain ⟨H',I',J',_,_,orbit,hit,_⟩ := witness
    have pair := (blocks H' I' J' orbit hit).2
    exact particle_together_select w kc lp select once hit.1 c
      (fun Ψ d move => ((pair Φ Ψ c d move).2 active).1)
  · obtain ⟨Φ,Ψ,c,d,lc,ld,same,ce,de,low,high,ct,dt⟩ :=
      particle_together_witness w kc two three first second hf.1 hg.1 pa pb ff fg hf.2.2 hg.2.2 once outer
    refine ⟨Φ,Ψ,c,d,lc,ld,same,ce,de,low,high,ct,dt,?_⟩
    intro H' I' J' orbit hit T'
    have pair := (blocks H' I' J' orbit hit).2
    exact particle_together_separate w kc lp two three select hit.1 c ce ct
      (fun _ _ c d move => (pair _ _ c d move).1)
  exact particle_together_families w kc lp two three four select first second neg hf hg pa ax
    (fun _ c active q => ((cases _ c active).1 q).mp) outer

#print axioms particle_together_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
