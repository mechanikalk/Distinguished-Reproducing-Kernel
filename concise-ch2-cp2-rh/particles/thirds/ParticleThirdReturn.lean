import ParticleThirdBalance
import ParticleThirdFrame
import ParticleThirdAll
import ParticleThirdExchange

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Resolve the two-image contribution to the quadratic return
    average and compare its scale against the phase gap and the
    number of thermal reports. -/
theorem particle_third_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r t g d p n, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q e g o ∧
      (am_mul Q e o t d e ∧ am_mul Q e o t p r ∧ am_mul Q e o t n g ∧
        IntrinsicSum Q d p e ∧ IntrinsicSum Q d n o ∧ ¬ SameRow Q p n ∧
        IntrinsicSum Q e n p ∧ (∃ c, IntrinsicSum Q n n c ∧ IntrinsicSum Q p c o) ∧
        ∀ a b, (IntrinsicSum Q e b a ∧ ∃ c, IntrinsicSum Q b b c ∧ IntrinsicSum Q a c o) ↔
          SameRow Q a p ∧ SameRow Q b n) ∧
      (∀ m x y, (am_mul Q e o m x r ∧ am_mul Q e o m y g ∧ IntrinsicSum Q e y x) ↔
        SameRow Q m t ∧ SameRow Q x p ∧ SameRow Q y n) ∧
      (∃ k U l, IntrinsicSum Q t e k ∧ am_mul Q e o r t U ∧ ZLabel Q e o r l ∧
        (∃ I J N W, SameRow Q I e ∧ ExchangeMode Q e o K U t U k k t l I J N W ∧ SameRow Q J n) ∧
        ∀ z A E F G, SameRow Q A e → ExchangeMode Q e o K U t U k k t z A E F G →
          (SameRow Q z l ↔ SameRow Q E n)) ∧
      (∃ a b z, SixthPair Q e o a b ∧ Critical Q e o a ∧ IntrinsicSum Q b z a ∧
        NormAt Q e o z t ∧ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
          (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L z I F R) ∧
      (∃ x R' S' F' G' A' B' C', TableAction K R' ∧ TableAction K S' ∧
        (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧ PairResolution Q e o F' G' ∧
        SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
        A' x e ∧ B' x e ∧ C' x e ∧ JointMode Q e o K R' S' r g A' ∧
        JointMode Q e o K R' S' r r B' ∧ JointMode Q e o K R' S' r g C' ∧
        CensusGain Q e o K R' S' A' n ∧ CensusGain Q e o K R' S' B' p ∧ CensusGain Q e o K R' S' C' n) ∧
      ∀ R' S', TableAction K R' → TableAction K S' →
        (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) →
        (∀ F', PowerSpace Q e o K r F' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
          (∀ q, CensusGain Q e o K R' S' F' q ↔
          (SameRow Q q p ∧ SectionMove R' F' F') ∨ (SameRow Q q n ∧ TraceGain Q e o R' S' F' g)) ∧
          ∀ q, CensusGain Q e o K R' S' F' q →
            ∀ x y z a b c, R' x y → S' x z → F' x a → F' y b → F' z c →
              ∃ i j u v, am_mul Q e o d a i ∧ am_mul Q e o q a j ∧
                IntrinsicSum Q b c u ∧ am_mul Q e o t j u ∧ IntrinsicSum Q i j v ∧
                ∀ l, IntrinsicSum Q a u l ↔ am_mul Q e o t v l) ∧
        (∀ q, (∃ F', PowerSpace Q e o K r F' ∧ (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧
            CensusGain Q e o K R' S' F' q) ↔
          SameRow Q q n ∨ (SameRow Q q p ∧
            ∃ H' c, SectionSpan Q e o (fun _ => True) K H' ∧ H' o c ∧
              (∃ x z, H' x z ∧ ¬ SameRow Q z c) ∧ SectionMove R' H' H'))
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
  obtain ⟨d,p,n,balance⟩ := particle_third_balance w two three neg
  have td := balance.1
  have tp := balance.2.1
  have tn := balance.2.2.1
  have gap := balance.2.2.2.2.2.2.1
  obtain ⟨a,b,ph⟩ := sixth_pair w
  obtain ⟨z,bz,norm,_,graph⟩ := particle_factor_gap w kc lp two three ph
  have dd : IntrinsicSum Q d d p := by
    obtain ⟨m,dm⟩ := add d d
    obtain ⟨u,tm,_⟩ := am_total w (ad_axis w td) m
    have ur := (an_group w).single (ag_distrib w dm td td tm) two
    have mp := (am_cancel w (roc_live w (rc_succ (count_one w) two) three) tm tp).mpr ur
    exact (ag_rows w am_refl am_refl mp).mp dm
  have critical := (particle_factor_six w ph).2.1
  refine ⟨r,t,g,d,p,n,two,three,neg,balance,particle_third_scale w two three neg tp tn gap,
    particle_third_exchange w kc lp two three four neg td dd tn,
    ⟨a,b,z,ph,critical,bz,norm,graph⟩,?_,
    fun _ _ ck dk back => particle_third_all w kc lp two three four neg opp td tp tn ck dk back⟩
  obtain ⟨x,R',S',F',G',A',B',C',ck,dk,back,pair,ff,fg,gg,ax,bx,cx,ma,mb,mc⟩ :=
    particle_third_frame w kc lp two three neg opp ph
  exact ⟨x,R',S',F',G',A',B',C',ck,dk,back,pair,ff,fg,gg,ax,bx,cx,ma,mb,mc,
    (particle_third_census w kc two three ma.1 ⟨x,e,ax,am_one_live w⟩).mpr ⟨g,tn,ma.2⟩,
    (particle_third_census w kc two three mb.1 ⟨x,e,bx,am_one_live w⟩).mpr ⟨r,tp,mb.2⟩,
    (particle_third_census w kc two three mc.1 ⟨x,e,cx,am_one_live w⟩).mpr ⟨g,tn,mc.2⟩⟩

#print axioms particle_third_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
