import ParticleCouplingFrame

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

/-- Classify the two-input graphs surviving simultaneous return,
    their freedom at a fixed first weight, and their diagonal restrictions. -/
theorem particle_coupling_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=

      ∃ f r t k g h l p, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      IntrinsicSum Q e g o ∧ IntrinsicSum Q r h o ∧
      am_mul Q e o t l g ∧ am_mul Q e o t p r ∧ IntrinsicSum Q e l p ∧
      ¬ SameRow Q p l ∧ (∃ c, IntrinsicSum Q l l c ∧ IntrinsicSum Q p c o) ∧
      (¬ ∃ a b, IntrinsicSum Q a a l ∧ IntrinsicSum Q a b p ∧ IntrinsicSum Q b b l) ∧
      PlaneFrame Q e o e e f ∧
      SharedAtom Q e o K L (PowerSpace Q e o K e) ∧ SharedAtom Q e o K L (PowerSpace Q e o K r) ∧
      (∀ a b, Aligned Q e a → Aligned Q e b →
        ∃ F', PowerSpace Q e o K e F' ∧ F' e a ∧ F' f b ∧
          ∀ G', PowerSpace Q e o K e G' → G' e a → G' f b → Equivalent F' G') ∧
      (∃ x, IntrinsicSum Q e f x ∧ ap_value Q e o x e e ∧ ap_value Q e o x f e ∧
        ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
          ∃ F', PowerSpace Q e o K r F' ∧ F' e a ∧ F' f b ∧ F' x c ∧
            ∀ G', PowerSpace Q e o K r G' → G' e a → G' f b → G' x c → Equivalent F' G') ∧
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
        (∀ H', SectionSpan Q e o (fun _ => True) K H' →
          (MotionGain Q e o (am_mul Q e o m) H' m ↔ PowerSpace Q e o K e H')) ∧
        (∀ H', SectionSpan Q e o (fun _ => True) K H' →
          (MotionGain Q e o (am_mul Q e o m) H' n ↔ PowerSpace Q e o K r H')) ∧
        ∃ x H' F' G' A' B' C' D' U' V' W' R' S',
          let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
          PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
          (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
          (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
          hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
          hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
          SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
          SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
          SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V' ∧
          TableAction K R' ∧ TableAction K S' ∧ (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
          TraceGain Q e o R' S' D' h ∧ TraceGain Q e o R' S' U' e ∧
          TraceGain Q e o R' S' V' e ∧ TraceGain Q e o R' S' W' h ∧
          (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
          (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
          (∀ q, CensusGain Q e o K R' S' C' q ↔ SameRow Q q l) ∧
          (∃ Φ, ProductReading Q e o K L Φ ∧
            (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
            (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
          (∀ R', (TableAction K R' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') ↔
              Equivalent R' (am_mul Q e o e) ∨ Equivalent R' (am_mul Q e o m) ∨
                Equivalent R' (am_mul Q e o n)) ∧
          (OuterReading Q e o F' B' e x e ∧ OuterReading Q e o G' A' e x o ∧
            ¬ OuterReading Q e o G' A' e x e) ∧
          (OuterReading Q e o F' C' e x e ∧ OuterReading Q e o G' B' e x o ∧
            ¬ OuterReading Q e o G' B' e x e) ∧
          (∀ Φ, Coupling Q e o t K Φ ↔
            (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
            (∀ x, PowerSpace Q e o K r (Φ x))) ∧
          (∀ i F' u, PowerSpace Q e o K e F' → F' u e → SectionOrder Q e o K i →
            AxisWeight Q e o K L i F' →
            (∀ H', PowerSpace Q e o K r H' →
              Coupling Q e o t K (OuterReading Q e o F' H') ∧
              (∀ y, AxisWeight Q e o K L i (fun x z => OuterReading Q e o F' H' x y z)) ∧
              Equivalent (OuterReading Q e o F' H' u) H') ∧
            ∀ Φ, Coupling Q e o t K Φ →
              ((∀ y, AxisWeight Q e o K L i (fun x z => Φ x y z)) ↔
                ∃ H', PowerSpace Q e o K r H' ∧ (∀ x, Equivalent (Φ x) (OuterReading Q e o F' H' x)) ∧
                  ∀ J', PowerSpace Q e o K r J' →
                    (∀ x, Equivalent (Φ x) (OuterReading Q e o F' J' x)) → Equivalent H' J')) ∧
          (∃ x, IntrinsicSum Q e f x ∧ F' x e ∧ G' x e ∧
            ∀ a b c d i j, Aligned Q e a → Aligned Q e b → Aligned Q e c →
              Aligned Q e d → Aligned Q e i → Aligned Q e j →
              ∃ Φ, Coupling Q e o t K Φ ∧ Φ e e a ∧ Φ e f b ∧ Φ e x c ∧
                Φ f e d ∧ Φ f f i ∧ Φ f x j ∧
                ∀ Ψ, Coupling Q e o t K Ψ → Ψ e e a → Ψ e f b → Ψ e x c →
                  Ψ f e d → Ψ f f i → Ψ f x j → ∀ u, Equivalent (Φ u) (Ψ u)) ∧
          (∀ Φ, Coupling Q e o t K Φ →
            PowerSpace Q e o K t (fun x z => Φ x x z) ∧
            (∀ x, Equivalent (Φ x) (CrossEvaluation Q e o F' G' (Φ e) (Φ f) x)) ∧
            ∃ a i j u v d b c, SectionChart Q e o f (Φ e) a i j o ∧
              SectionChart Q e o f (Φ f) u v d o ∧ IntrinsicSum Q i u b ∧ IntrinsicSum Q j v c ∧
              SectionChart Q e o f (fun x z => Φ x x z) a b c d) ∧
          (∀ D', PowerSpace Q e o K t D' ↔
            ∀ i j, Aligned Q e i → Aligned Q e j →
              ∃ Φ, Coupling Q e o t K Φ ∧ Equivalent (fun x z => Φ x x z) D' ∧
                (∃ a, SectionChart Q e o f (Φ e) a i j o) ∧
                ∀ Ψ, Coupling Q e o t K Ψ → Equivalent (fun x z => Ψ x x z) D' →
                  (∃ b, SectionChart Q e o f (Ψ e) b i j o) → ∀ x, Equivalent (Φ x) (Ψ x)) ∧
          (∀ Z', PowerSpace Q e o K e Z' →
            ∃ H' J', PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r J' ∧
              SectionProduct Q e o G' Z' H' ∧ SectionProduct Q e o F' Z' J') ∧
          (∀ R', TableAction K R' → TableAction L R' → ∀ Φ, Coupling Q e o t K Φ →
            ∃ Ψ, Coupling Q e o t K Ψ ∧ (∀ x y v z, R' y v → (Ψ x y z ↔ Φ x v z)) ∧
              ∀ i, (∀ v, AxisWeight Q e o K L i (fun x z => Φ x v z)) →
                ∀ y, AxisWeight Q e o K L i (fun x z => Ψ x y z)) ∧
          (∀ R', (TableAction K R' ∧ PreservesDiagonal Q e o t K R' ↔
            ∃ s, NormAt Q e o s e ∧ Equivalent R' (am_mul Q e o s)) ∧
            (TableAction K R' → PreservesDiagonal Q e o t K R' →
              ∃ q, ∀ H', PowerSpace Q e o K r H' → MotionGain Q e o R' H' q)) ∧
          (∃ R', TableAction K R' ∧ TableAction L R' ∧ R' e f ∧ R' f e ∧
            ¬ PreservesDiagonal Q e o t K R' ∧
            (∀ x y z, R' x y → (A' x z ↔ C' y z)) ∧
            (∀ x y z, R' x y → (B' x z ↔ B' y z)) ∧
            (∀ x y z, R' x y → (C' x z ↔ A' y z))) ∧
          (∀ Φ, Coupling Q e o t K Φ →
            ((∀ x, Φ x x o) ↔
              ∃ Z', PowerSpace Q e o K e Z' ∧ SectionProduct Q e o G' Z' (Φ e) ∧
                SectionProduct Q e o F' Z' (SectionScale Q e o g (Φ f)) ∧
                ∀ W', PowerSpace Q e o K e W' → SectionProduct Q e o G' W' (Φ e) →
                  SectionProduct Q e o F' W' (SectionScale Q e o g (Φ f)) → Equivalent Z' W')) ∧
          ∀ H' J', PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
          ((∀ x a b c d z, F' x a → G' x b → H' x c → J' x d →
            am_mul Q e o a c z → am_mul Q e o b d z) ↔
          ∃ Z', PowerSpace Q e o K e Z' ∧ SectionProduct Q e o G' Z' H' ∧
            SectionProduct Q e o F' Z' J' ∧ ∀ W', PowerSpace Q e o K e W' →
              SectionProduct Q e o G' W' H' → SectionProduct Q e o F' W' J' → Equivalent Z' W')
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
  obtain ⟨d,p,l,td,tp,tl,_,dl,diff,gap,sum,_⟩ := particle_third_balance w two three neg
  have rl := az_diff_axis w (ad_axis w (am_reverse w td)) (ad_axis w (am_zero_left (x:=e))) dl
  obtain ⟨_,lin,quad,_⟩ := particle_four_atoms w kc lp two three four
  refine ⟨f,r,t,k,g,h,l,p,two,three,four,neg,opp,tl,tp,gap,diff,sum,
    particle_composition_obstruction w two diff,particle_primitive_basis w,lin,quad,
    particle_coupling_two w kc two three,particle_coupling_three w kc two three,sixth_pair w,?_⟩
  intro a b ph
  obtain ⟨_,ca,cb,_⟩ := particle_factor_six w ph
  obtain ⟨z,bz,norm,_,graph⟩ := particle_factor_gap w kc lp two three ph
  obtain ⟨m,_,aa,_⟩ := particle_trace_phase w ph neg
  obtain ⟨n,_,bb,_⟩ := particle_trace_phase w (sixth_reverse w ph) neg
  obtain ⟨me,ne,dist,mm,nn,mn,roots⟩ := particle_center_roots w ph aa bb
  exact ⟨ca,cb,⟨z,bz,norm,graph⟩,m,n,aa,bb,me,ne,dist,mm,nn,mn,roots,
    particle_coupling_linear w kc two three mm mn me ne dist,
    particle_coupling_quadratic w kc two three mm mn me ne dist,
    particle_coupling_frame w kc lp two three four neg opp ph tp tl rl gap roots mm mn me ne dist⟩

#print axioms particle_coupling_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
