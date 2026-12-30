import ParticleCovarianceReturn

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

/-- The second input can be any live quadratic. As in
    particle_coupling_outer, both slices have the required order.
    Here no weight on the first reading has been assumed. -/
theorem particle_probe_outer (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (pf : PowerSpace Q e o K e F') (fu : F' u e)
    (ph : PowerSpace Q e o K r H') (live : ∃ y z, H' y z ∧ ¬ SameRow Q z o) :
    Coupling Q e o t K (OuterReading Q e o F' H') ∧
      (∃ x y z, OuterReading Q e o F' H' x y z ∧ ¬ SameRow Q z o) ∧
      ∀ x, (∀ y, OuterReading Q e o F' H' x y o) ↔ F' x o := by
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
  obtain ⟨v,c,vc,nc⟩ := live
  refine ⟨(select _).mpr ⟨left,right⟩,⟨u,v,c,⟨e,c,fu,vc,am_one_left⟩,nc⟩,?_⟩
  intro x
  constructor
  · intro all
    obtain ⟨a,b,xa,vb,ab⟩ := all v
    rcases (am_zero w ab).mp (am_refl) with ao|bo
    · exact particle_section_rows w kc pf.1 xa ao
    exact False.elim (nc (am_trans (particle_section_single w kc two three ph.1 vc vb) bo))
  intro xo y
  obtain ⟨b,yb⟩ := (particle_span w kc two three ph.1 y).1
  exact ⟨o,b,xo,yb,am_zero_left⟩

#print axioms particle_probe_outer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
