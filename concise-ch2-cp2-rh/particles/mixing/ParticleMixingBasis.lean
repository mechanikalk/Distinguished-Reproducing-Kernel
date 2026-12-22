import ParticleMixingColumn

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

/-- Divide the three target coefficients by the live entries and
    interpolate on the recovered probes. Conversely the probes recover
    the three mixture coefficients from agreement on the full graph. -/
theorem particle_mixing_basis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e l)
    (row : BlockTwo Q e o f x e e e o) (left : BlockTwo Q e o f y m e n o)
    (right : BlockTwo Q e o f z n e m o)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (onto : ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      ∃ U', PowerSpace Q e o K r U' ∧ U' x a ∧ U' y b ∧ U' z c)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (h : SectionChart Q e o f H' i j k o)
    (s : SectionChart Q e o f I' A j C o)
    (u : SectionChart Q e o f J' B j D o)
    (mi : am_mul Q e o m i A) (ni : am_mul Q e o n i B)
    (nk : am_mul Q e o n k C) (mk : am_mul Q e o m k D)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k)
    (ei : ¬ SameRow Q i o) (ej : ¬ SameRow Q j o) (ek : ¬ SameRow Q k o) :
    let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
      SectionAdd Q (SectionScale Q e o a H')
        (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
    let basis := fun (H' I' J' : X → X → Prop) =>
      (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        PowerSpace Q e o K r (mix H' I' J' a b c)) ∧
      ∀ D', PowerSpace Q e o K r D' →
        ∃ a b c, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Equivalent (mix H' I' J' a b c) D' ∧
          ∀ u v w, Aligned Q e u → Aligned Q e v → Aligned Q e w → Equivalent (mix H' I' J' u v w) D' →
            SameRow Q a u ∧ SameRow Q b v ∧ SameRow Q c w
    basis H' I' J' := by
  intro mix basis
  have space := (particle_power_space w kc lp r).2.1
  have ord : SectionOrder Q e o K r := (particle_spectrum w kc two three).mpr
    (.inr (.inr (.inl am_refl)))
  refine ⟨fun a b c ra rb rc => space.2 _ _ (space.1 a _ ra ph)
    (space.2 _ _ (space.1 b _ rb pi) (space.1 c _ rc pj)),?_⟩
  intro D' pd
  obtain ⟨R,S,T,rR,rS,rT,chart⟩ := (particle_block_complete w kc two three pd.1).2.2.1 pd.2
  obtain ⟨F,fi⟩ := ap_divide w ri rR ei
  obtain ⟨E,ej'⟩ := ap_divide w rj rS ej
  obtain ⟨G,gk⟩ := ap_divide w rk rT ek
  obtain ⟨U',pu,xu,yv,zw⟩ := onto E F G (ad_axis w ej') (ad_axis w fi) (ad_axis w gk)
  obtain ⟨b,a,c,rb,ra,rc,fit⟩ := (particle_block_complete w kc two three pu.1).2.2.1 pu.2
  have iv := aq_comm w fi ri
  have ju := aq_comm w ej' rj
  have kw := aq_comm w gk rk
  obtain ⟨pm,mt⟩ := particle_mixing_chart w kc lp two three row left right ph pi pj h s u mi ni nk mk ri rj rk
    ra rb rc pu fit xu yv zw iv ju kw
  have cd := (particle_block_chart w (d:=o)).2.1 chart
  refine ⟨a,b,c,ra,rb,rc,particle_coupling_chart w kc two three four ord pm pd mt cd,?_⟩
  intro a' b' c' ra' rb' rc' eq
  obtain ⟨V',span,power,other⟩ := (particle_block_realize w kc two three).2.1 b' a' c' rb' ra' rc'
  have pv : PowerSpace Q e o K r V' := ⟨span,power⟩
  obtain ⟨E',xe⟩ := (particle_span w kc two three span x).1
  obtain ⟨F',yf⟩ := (particle_span w kc two three span y).1
  obtain ⟨G',zg⟩ := (particle_span w kc two three span z).1
  obtain ⟨_,if',_⟩ := am_total w ri F'
  obtain ⟨_,je',_⟩ := am_total w rj E'
  obtain ⟨_,kg',_⟩ := am_total w rk G'
  obtain ⟨_,ct⟩ := particle_mixing_chart w kc lp two three row left right ph pi pj h s u mi ni nk mk ri rj rk
    ra' rb' rc' pv other xe yf zg if' je' kg'
  obtain ⟨rr,ss,tt,_⟩ := particle_chart_unique w kc two three pd.1 (particle_chart_equiv ct eq) cd
  have uv := unique U' V' E F G pu pv xu yv zw
    (particle_section_rows w kc span xe ((am_cancel w ej je' ju).mpr ss))
    (particle_section_rows w kc span yf ((am_cancel w ei if' iv).mpr rr))
    (particle_section_rows w kc span zg ((am_cancel w ek kg' kw).mpr tt))
  obtain ⟨bb,aa,cc,_⟩ := particle_chart_unique w kc two three span
    (particle_chart_equiv ((particle_block_chart w (d:=o)).2.1 fit) uv)
    ((particle_block_chart w (d:=o)).2.1 other)
  exact ⟨aa,bb,cc⟩

#print axioms particle_mixing_basis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
