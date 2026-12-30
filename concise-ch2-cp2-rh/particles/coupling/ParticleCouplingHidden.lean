import ParticleCouplingOverlap
import ParticleCouplingSix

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

/-- The two degrees of freedom invisible on the diagonal together
    form one linear section. In the two coefficient rows the same
    section occurs with opposite signs and exchanged frame factors. -/
theorem particle_coupling_hidden (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (neg : IntrinsicSum Q e g o) :
    ∀ Φ, Coupling Q e o t K Φ →
      ((∀ x, Φ x x o) ↔
        ∃ Z', PowerSpace Q e o K e Z' ∧ SectionProduct Q e o G' Z' (Φ e) ∧
          SectionProduct Q e o F' Z' (SectionScale Q e o g (Φ f)) ∧
          ∀ W', PowerSpace Q e o K e W' → SectionProduct Q e o G' W' (Φ e) →
            SectionProduct Q e o F' W' (SectionScale Q e o g (Φ f)) → Equivalent Z' W') := by
  intro Φ test
  have right := ((select Φ).mp test).2
  have ph := right e
  have pj := right f
  have rg := ad_axis w (sign_unit w neg)
  have pn := (particle_power_space w kc lp r).2.1.1 g _ rg pj
  have expand := particle_coupling_expand w kc lp two three select first second test
  have pf := (particle_primitive_label w kc two three).mpr ⟨e,first⟩
  have pg := (particle_primitive_label w kc two three).mpr ⟨f,second⟩
  refine Iff.trans ?_ (particle_coupling_overlap w kc two three first second ph pn)
  constructor
  · intro blank x a b c d z fa gb hc jd ac
    obtain ⟨i,j,fi,gj,s,t',⟨u,hu,iu⟩,⟨v,jv,jm⟩,st⟩ := (expand x x o).mp (blank x)
    have sz := am_congr w iu ac (particle_section_single w kc two three pf.1 fi fa)
      (particle_section_single w kc two three ph.1 hu hc)
    obtain ⟨p,gp,_⟩ := am_total w rg v
    have bd := raq_cross w gp jm (sign_mul w neg (an_swap w st))
    exact am_move w bd (particle_section_single w kc two three pg.1 gj gb)
      (particle_section_single w kc two three pn.1 ⟨v,jv,gp⟩ jd) sz
  intro eq x
  obtain ⟨a,fa⟩ := (particle_span w kc two three pf.1 x).1
  obtain ⟨b,gb⟩ := (particle_span w kc two three pg.1 x).1
  obtain ⟨c,hc⟩ := (particle_span w kc two three ph.1 x).1
  obtain ⟨v,jv⟩ := (particle_span w kc two three pj.1 x).1
  obtain ⟨z,ac,_⟩ := am_total w (particle_section_aligned w kc pf.1 fa) c
  obtain ⟨d,gd,_⟩ := am_total w rg v
  obtain ⟨p,bv,_⟩ := am_total w (particle_section_aligned w kc pg.1 gb) v
  have bd := eq x a b c d z fa gb hc ⟨v,jv,gd⟩ ac
  have gz := raq_cross w bv gd bd
  have zero := ad_right w (an_group w) neg am_one_left gz am_zero_left
  exact (expand x x o).mpr ⟨a,b,fa,gb,z,p,⟨c,hc,ac⟩,⟨v,jv,bv⟩,an_swap w zero⟩

#print axioms particle_coupling_hidden
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
