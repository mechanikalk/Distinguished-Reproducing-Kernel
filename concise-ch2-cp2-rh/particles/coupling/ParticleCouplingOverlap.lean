import ParticleCenterReturn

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

/-- On a common scaling order the chart through the first unit
    determines the full section. This recovers the missing axis
    after cancellation on the chart. -/
theorem particle_coupling_slice (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (order : SectionOrder Q e o K j)
    (sf : PowerSpace Q e o K j F') (sg : PowerSpace Q e o K j G')
    (agree : ∀ x z, ap_value Q e o x e e → F' x z → G' x z) : Equivalent F' G' := by
  obtain ⟨k,four⟩ := (an_group w).reversible.toProbeSum.total t e
  obtain ⟨a,b,c,d,_,_,_,_,chart,_,test⟩ :=
    particle_chart_complete w kc two three four order sf.1 sf.2
  have read : SectionChart Q e o f G' a b c d := by
    rintro s x ⟨re,rs,y,sy,ey⟩
    obtain ⟨z,fz,val⟩ := chart s x ⟨re,rs,y,sy,ey⟩
    exact ⟨z,agree x z (ap_coordinates w ey sy re).1 fz,val⟩
  exact (test G' sg.1 sg.2 a b c d read).mpr ⟨am_refl,am_refl,am_refl,am_refl⟩

/-- The two ways to form a cubic agree exactly when the quadratics
    have one common linear quotient after exchanging the frame factors.
    Neither quadratic is required to be live. -/
theorem particle_coupling_overlap (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (ph : PowerSpace Q e o K r H') (pj : PowerSpace Q e o K r J') :
    (∀ x a b c d z, F' x a → G' x b → H' x c → J' x d →
      am_mul Q e o a c z → am_mul Q e o b d z) ↔
    ∃ Z', PowerSpace Q e o K e Z' ∧ SectionProduct Q e o G' Z' H' ∧
      SectionProduct Q e o F' Z' J' ∧ ∀ W', PowerSpace Q e o K e W' →
        SectionProduct Q e o G' W' H' → SectionProduct Q e o F' W' J' → Equivalent Z' W' := by
  constructor
  · intro eq
    have frame := particle_primitive_basis w
    have fo := (first f o).mpr (ap_swap w frame.2.2.2 am_star_zero)
    have ge := (second f e).mpr frame.2.2.1
    have jo : J' f o := by
      obtain ⟨c,hc⟩ := (particle_span w kc two three ph.1 f).1
      obtain ⟨d,jd⟩ := (particle_span w kc two three pj.1 f).1
      have ed := eq f o e c d o fo ge hc jd am_zero_left
      exact particle_section_rows w kc pj.1 jd (am_congr w am_one_left ed am_refl am_refl)
    obtain ⟨v,div⟩ := particle_factor_divide w kc two three pj jo
    let Z' := fun x a => ap_value Q e o x v a
    have pz := (particle_primitive_label w kc two three (F':=Z')).mpr ⟨v,fun _ _ => Iff.rfl⟩
    have fz : SectionProduct Q e o F' Z' J' :=
      fun x a b c fa zb jc => div x a b c ((first x a).mp fa) zb jc
    have pg := (particle_primitive_label w kc two three).mpr ⟨f,second⟩
    obtain ⟨U',pu,gu⟩ := particle_product_make w kc two three pg pz
    have order : SectionOrder Q e o K r := (particle_spectrum w kc two three).mpr
      (.inr (.inr (.inl am_refl)))
    have same : Equivalent H' U' := by
      refine particle_coupling_slice w kc two three order ph pu ?_
      intro x c xe hc
      have fe := (first x e).mpr xe
      obtain ⟨b,gb⟩ := (particle_span w kc two three pg.1 x).1
      obtain ⟨d,jd⟩ := (particle_span w kc two three pj.1 x).1
      obtain ⟨i,zi⟩ := (particle_span w kc two three pz.1 x).1
      obtain ⟨z,uz⟩ := (particle_span w kc two three pu.1 x).1
      have id' := am_congr w am_one_left (fz x e i d fe zi jd) am_refl am_refl
      have bd := eq x e b c d c fe gb hc jd am_one_left
      exact particle_section_rows w kc pu.1 uz (am_congr w (gu x b i z gb zi uz) bd am_refl id')
    refine ⟨Z',pz,fun x a b c ga zb hc => gu x a b c ga zb ((same x c).mp hc),fz,?_⟩
    intro W' pw _ fw
    have one : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
    refine particle_coupling_slice w kc two three one pz pw ?_
    intro x i xe zi
    have fe := (first x e).mpr xe
    obtain ⟨d,jd⟩ := (particle_span w kc two three pj.1 x).1
    obtain ⟨p,wp⟩ := (particle_span w kc two three pw.1 x).1
    exact particle_section_rows w kc pw.1 wp ((am_cancel w (am_one_live w)
      (fw x e p d fe wp jd) (fz x e i d fe zi jd)).mpr am_refl)
  rintro ⟨Z',pz,gz,fz,_⟩ x a b c d z fa gb hc jd ac
  obtain ⟨i,zi⟩ := (particle_span w kc two three pz.1 x).1
  exact raq_cross w (fz x a i d fa zi jd) (gz x b i c gb zi hc) ac

#print axioms particle_coupling_slice
#print axioms particle_coupling_overlap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
