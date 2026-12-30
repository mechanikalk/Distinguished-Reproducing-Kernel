import ParticleCouplingDiagonal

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

theorem particle_coupling_chart (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j)
    (ph : PowerSpace Q e o K j H') (pj : PowerSpace Q e o K j J')
    (ch : SectionChart Q e o f H' a b c d) (cj : SectionChart Q e o f J' a b c d) :
    Equivalent H' J' := by
  obtain ⟨_,_,_,_,_,_,_,_,known,_,test⟩ := particle_chart_complete w kc two three four order ph.1 ph.2
  exact (test J' pj.1 pj.2 a b c d cj).mpr (particle_chart_unique w kc two three ph.1 known ch)

/-- Once the diagonal and the two remaining entries in the first
    coefficient row are fixed, both coefficient rows are determined. -/
theorem particle_coupling_recover (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (test : Coupling Q e o t K Φ) (other : Coupling Q e o t K Ψ)
    (eq : Equivalent (fun x z => Φ x x z) (fun x z => Ψ x x z))
    (phi : SectionChart Q e o f (Φ e) h i j o)
    (psi : SectionChart Q e o f (Ψ e) l i j o) :
    ∀ x, Equivalent (Φ x) (Ψ x) := by
  have left := ((select Φ).mp test).2
  have right := ((select Ψ).mp other).2
  obtain ⟨_,a,I,J,u,v,d,b,c,fe,ff,iu,jv,cd⟩ :=
    particle_coupling_diagonal w kc lp two three select first second test
  obtain ⟨pe,A,U,V,p,q,D,B,C,ge,gf,up,vq,ce⟩ :=
    particle_coupling_diagonal w kc lp two three select first second other
  obtain ⟨aa,bb,cc,dd⟩ := particle_chart_unique w kc two three pe.1 (particle_chart_equiv cd eq) ce
  obtain ⟨_,ii,jj,_⟩ := particle_chart_unique w kc two three (left e).1 fe phi
  obtain ⟨_,ui,vj,_⟩ := particle_chart_unique w kc two three (right e).1 ge psi
  have ix := am_trans ii (am_rev ui)
  have jy := am_trans jj (am_rev vj)
  have sameU := (an_group w).cancel ((ag_rows w ix am_refl am_refl).mp iu) up bb
  have sameV := (an_group w).cancel ((ag_rows w jy am_refl am_refl).mp jv) vq cc
  have ord : SectionOrder Q e o K r := (particle_spectrum w kc two three).mpr
    (.inr (.inr (.inl am_refl)))
  exact particle_coupling_unique w kc two three select test other
    (particle_coupling_chart w kc two three four ord (left e) (right e)
      (particle_chart_rows w fe ⟨aa,ix,jy,am_refl⟩) ge)
    (particle_coupling_chart w kc two three four ord (left f) (right f)
      (particle_chart_rows w ff ⟨sameU,sameV,dd,am_refl⟩) gf)

/-- Every cubic has exactly two independently variable scalar entries
    before restriction. The zero cubic is included. -/
theorem particle_coupling_lift (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a) :
    ∀ D', PowerSpace Q e o K t D' ↔
      ∀ i j, Aligned Q e i → Aligned Q e j →
        ∃ Φ, Coupling Q e o t K Φ ∧ Equivalent (fun x z => Φ x x z) D' ∧
          (∃ a, SectionChart Q e o f (Φ e) a i j o) ∧
          ∀ Ψ, Coupling Q e o t K Ψ → Equivalent (fun x z => Ψ x x z) D' →
            (∃ b, SectionChart Q e o f (Ψ e) b i j o) → ∀ x, Equivalent (Φ x) (Ψ x) := by
  intro D'
  constructor
  · intro pd i j ri rj
    obtain ⟨a,b,c,d,ra,rb,rc,rd,fitD⟩ := (particle_block_complete w kc two three pd.1).2.2.2 pd.2
    obtain ⟨u,iu⟩ := (an_group w).reversible.onto i b
    obtain ⟨v,jv⟩ := (an_group w).reversible.onto j c
    have ru := az_diff_axis w ri rb iu
    have rv := az_diff_axis w rj rc jv
    have make := (particle_block_realize w kc two three).2.1
    obtain ⟨H',sh,qh,fit⟩ := make a i j ra ri rj
    obtain ⟨J',sj,qj,aux⟩ := make u v d ru rv rd
    have ph : PowerSpace Q e o K r H' := ⟨sh,qh⟩
    have pj : PowerSpace Q e o K r J' := ⟨sj,qj⟩
    let Φ := CrossEvaluation Q e o F' G' H' J'
    obtain ⟨test,ea,fb⟩ := particle_coupling_realize w kc lp two three select first second ph pj
    obtain ⟨pe,cs⟩ := particle_coupling_coeff w kc lp two three select first second test
      ph pj ea fb fit aux ra ri rj ru rv rd iu jv
    have ord : SectionOrder Q e o K t := (particle_spectrum w kc two three).mpr
      (.inr (.inr (.inr am_refl)))
    have eq : Equivalent (fun x z => Φ x x z) D' := particle_coupling_chart w kc two three four
      ord pe pd cs ((particle_block_chart w).2.2 fitD)
    have phi : SectionChart Q e o f (Φ e) a i j o :=
      particle_chart_equiv ((particle_block_chart w (d:=o)).2.1 fit) (fun x z => (ea x z).symm)
    refine ⟨Φ,test,eq,⟨a,phi⟩,?_⟩
    rintro Ψ other same ⟨l,psi⟩
    exact particle_coupling_recover w kc lp two three four select first second test other
      (fun x z => (eq x z).trans (same x z).symm) phi psi
  intro make
  obtain ⟨Φ,test,eq,_⟩ := make o o (am_null w) (am_null w)
  exact (particle_power_space w kc lp t).2.2.1 _ _
    (particle_coupling_diagonal w kc lp two three select first second test).1 eq

#print axioms particle_coupling_chart
#print axioms particle_coupling_recover
#print axioms particle_coupling_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
