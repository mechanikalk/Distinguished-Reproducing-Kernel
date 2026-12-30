import ParticleCouplingTest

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

/-- Evaluate the two factors independently before taking the product. -/
def OuterReading (Q : X → X → Prop) (e o : X) (F' H' : X → X → Prop) (x y z : X) : Prop :=
  ∃ a b, F' x a ∧ H' y b ∧ am_mul Q e o a b z

theorem particle_coupling_outer (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (pf : PowerSpace Q e o K e F') (fu : F' u e) (wf : AxisWeight Q e o K L i F')
    (ph : PowerSpace Q e o K r H') :
    Coupling Q e o t K (OuterReading Q e o F' H') ∧
      (∀ y, AxisWeight Q e o K L i (fun x z => OuterReading Q e o F' H' x y z)) ∧
      Equivalent (OuterReading Q e o F' H' u) H' := by
  have right : ∀ x, PowerSpace Q e o K r (OuterReading Q e o F' H' x) := by
    intro x
    obtain ⟨a,fa⟩ := (particle_span w kc two three pf.1 x).1
    have space := particle_power_space w kc lp r
    refine space.2.2.1 _ _ (space.2.1.1 a _ (particle_section_aligned w kc pf.1 fa) ph) ?_
    intro y z
    constructor
    · rintro ⟨b,hb,ab⟩
      exact ⟨a,b,fa,hb,ab⟩
    rintro ⟨c,b,fc,hb,cb⟩
    exact ⟨b,hb,am_move w cb (particle_section_single w kc two three pf.1 fc fa) am_refl am_refl⟩
  have ratio : ∀ y b, H' y b → SectionRatio Q e o F'
      (fun x z => OuterReading Q e o F' H' x y z) b := by
    rintro y b hb x a z fa ⟨c,d,fc,hd,cd⟩
    exact aq_comm w (am_move w cd (particle_section_single w kc two three pf.1 fc fa)
      (particle_section_single w kc two three ph.1 hd hb) am_refl) (particle_section_aligned w kc ph.1 hb)
  have left : ∀ y, PowerSpace Q e o K e (fun x z => OuterReading Q e o F' H' x y z) := by
    intro y
    obtain ⟨b,hb⟩ := (particle_span w kc two three ph.1 y).1
    have space := particle_power_space w kc lp e
    refine space.2.2.1 _ _ (space.2.1.1 b _ (particle_section_aligned w kc ph.1 hb) pf) ?_
    intro x z
    constructor
    · rintro ⟨a,fa,ba⟩
      exact ⟨a,b,fa,hb,aq_comm w ba (particle_section_aligned w kc pf.1 fa)⟩
    intro prod
    obtain ⟨a,fa⟩ := (particle_span w kc two three pf.1 x).1
    exact ⟨a,fa,ratio y b hb x a z fa prod⟩
  refine ⟨(select _).mpr ⟨left,right⟩,?_,?_⟩
  · intro y
    obtain ⟨b,hb⟩ := (particle_span w kc two three ph.1 y).1
    exact particle_line_scale w kc two three pf.1 (ratio y b hb) wf
  intro y z
  constructor
  · rintro ⟨a,b,fa,hb,ab⟩
    exact particle_section_rows w kc ph.1 hb (am_congr w am_one_left ab
      (particle_section_single w kc two three pf.1 fu fa) am_refl)
  exact fun hz => ⟨e,z,fu,hz,am_one_left⟩

/-- One fixed primitive weight in the first argument leaves exactly
    the entire quadratic section space on the second. -/
theorem particle_coupling_weight (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x))) :
    ∀ i F' u, PowerSpace Q e o K e F' → F' u e → SectionOrder Q e o K i →
      AxisWeight Q e o K L i F' →
      (∀ H', PowerSpace Q e o K r H' →
        Coupling Q e o t K (OuterReading Q e o F' H') ∧
        (∀ y, AxisWeight Q e o K L i (fun x z => OuterReading Q e o F' H' x y z)) ∧
        Equivalent (OuterReading Q e o F' H' u) H') ∧
      ∀ Φ, Coupling Q e o t K Φ →
        ((∀ y, AxisWeight Q e o K L i (fun x z => Φ x y z)) ↔
          ∃ H', PowerSpace Q e o K r H' ∧ (∀ x, Equivalent (Φ x) (OuterReading Q e o F' H' x)) ∧
            ∀ J', PowerSpace Q e o K r J' →
              (∀ x, Equivalent (Φ x) (OuterReading Q e o F' J' x)) → Equivalent H' J') := by
  intro i F' u pf fu ord wf
  have make := fun H' (ph : PowerSpace Q e o K r H') =>
    particle_coupling_outer w kc lp two three select pf fu wf ph
  refine ⟨make,?_⟩
  intro Φ test
  obtain ⟨left,right⟩ := (select Φ).mp test
  have one : SectionOrder Q e o K e := ⟨F',pf.1,⟨u,e,fu,am_one_live w⟩,pf.2⟩
  constructor
  · intro weight
    refine ⟨Φ u,right u,?_,?_⟩
    · intro x y z
      obtain ⟨l,ratio,_⟩ := particle_line_ratio w kc lp two three four one pf (left y)
        ⟨u,e,fu,am_one_live w⟩ ord wf (weight y)
      have read : ∀ a b c, F' x a → Φ u y b → Φ x y c → am_mul Q e o a b c := by
        intro a b c fa ub xc
        have lb := ratio u e b fu ub
        have same := am_congr w (am_one_right w (ad_axis w lb)) lb am_refl am_refl
        exact aq_comm w (am_move w (ratio x a c fa xc) same am_refl am_refl)
          (particle_section_aligned w kc pf.1 fa)
      constructor
      · intro xz
        obtain ⟨a,fa⟩ := (particle_span w kc two three pf.1 x).1
        obtain ⟨b,ub⟩ := (particle_span w kc two three (right u).1 y).1
        exact ⟨a,b,fa,ub,read a b z fa ub xz⟩
      rintro ⟨a,b,fa,ub,ab⟩
      obtain ⟨c,xc⟩ := (particle_span w kc two three (right x).1 y).1
      exact particle_section_rows w kc (right x).1 xc (am_congr w (read a b c fa ub xc) ab am_refl am_refl)
    intro J' pj eq y z
    exact (eq u y z).trans ((make J' pj).2.2 y z)
  rintro ⟨H',ph,eq,_⟩ y
  have weight := (make H' ph).2.1 y
  intro R' ck cl fix s phase
  obtain ⟨l,pow,gain⟩ := weight R' ck cl fix s phase
  exact ⟨l,pow,fun x v a b xv xa vb =>
    gain x v a b xv ((eq x y a).mp xa) ((eq v y b).mp vb)⟩

#print axioms OuterReading
#print axioms particle_coupling_outer
#print axioms particle_coupling_weight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
