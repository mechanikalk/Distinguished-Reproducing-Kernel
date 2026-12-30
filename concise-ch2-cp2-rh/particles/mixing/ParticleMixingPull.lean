import ParticleSharedReturn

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

/-- Read the transverse involution on an arbitrary quadratic. -/
theorem particle_mixing_pull (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e l) (neg : IntrinsicSum Q e g o)
    (kt : TableAction K T') (lt : TableAction L T')
    (carry : ∀ x z a b c, T' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
      FramePoint Q e o f z a c)
    (ph : PowerSpace Q e o K r H') (pu : PowerSpace Q e o K r U')
    (ch : SectionChart Q e o f H' i j k o) (cu : SectionChart Q e o f U' A j B o)
    (gi : am_mul Q e o g i A) (gk : am_mul Q e o g k B) :
    SectionMove T' (SectionScale Q e o g U') H' := by
  have ord : SectionOrder Q e o K r := (particle_spectrum w kc two three).mpr
    (.inr (.inr (.inl am_refl)))
  have gg := sign_unit w neg
  have rg := ad_axis w gg
  have ge := am_one_right w rg
  obtain ⟨v,gj,_⟩ := am_total w rg j
  have space := particle_power_space w kc lp r
  obtain ⟨D',pd,mv⟩ := particle_space_pull space kt lt ph
  have pulled : SectionChart Q e o f D' i v k o := by
    intro s x point
    obtain ⟨y,xy⟩ := kt.total x
    obtain ⟨c,gs,_⟩ := am_total w rg s
    obtain ⟨z,hz,ray⟩ := ch c y (carry x y e s c xy point gs)
    exact ⟨z,(mv x y z xy).mpr hz,
      particle_dilate w gg ge gj am_one_left (am_zero_right w rg)
        point.2.1 (aq_comm w gs point.2.1) ray⟩
  have scaled := particle_chart_scale w cu (particle_reassociate w gg gi am_one_left)
    gj (particle_reassociate w gg gk am_one_left) (am_zero_right w rg)
  have eq := particle_coupling_chart w kc two three four ord (space.2.1.1 g _ rg pu) pd scaled pulled
  intro x y xy z
  exact (eq x z).trans (mv x y z xy)

/-- On the two full tables the same involution retains the minus
    sign in the first row and cancels it in the second. -/
theorem particle_mixing_signs (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (ft : MotionGain Q e o T' F' e) (gt : MotionGain Q e o T' G' g)
    (move : SectionMove T' (SectionScale Q e o g U') H') :
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    carries T' F' (SectionScale Q e o g U') F' H' ∧ carries T' G' U' G' H' := by
  intro carries
  have gg := sign_unit w neg
  have same : ∀ x u, T' x u → ∀ a, F' x a ↔ F' u a := by
    intro x u xu a
    constructor
    · intro xa
      obtain ⟨b,ub⟩ := (particle_span w kc two three pf.1 u).1
      exact particle_section_rows w kc pf.1 ub
        (am_congr w (ft _ _ _ _ xu xa ub) am_one_left am_refl am_refl)
    intro ua
    obtain ⟨b,xb⟩ := (particle_span w kc two three pf.1 x).1
    exact particle_section_rows w kc pf.1 xb
      (am_congr w am_one_left (ft _ _ _ _ xu xb ua) am_refl am_refl)
  constructor
  · intro x u y v xu yv z
    constructor
    · rintro ⟨a,b,xa,yb,ab⟩
      exact ⟨a,b,(same _ _ xu a).mp xa,(move yv b).mp yb,ab⟩
    rintro ⟨a,b,ua,vb,ab⟩
    exact ⟨a,b,(same _ _ xu a).mpr ua,(move yv b).mpr vb,ab⟩
  intro x u y v xu yv z
  constructor
  · rintro ⟨a,b,xa,yb,ab⟩
    obtain ⟨c,uc⟩ := (particle_span w kc two three pg.1 u).1
    obtain ⟨d,gb,_⟩ := am_total w (ad_axis w gg) b
    exact ⟨c,d,uc,(move yv d).mp ⟨b,yb,gb⟩,aq_quad w gg ab (gt x u a c xu xa uc) gb am_one_left⟩
  rintro ⟨c,d,uc,vd,cd⟩
  obtain ⟨b,yb,gb⟩ := (move yv d).mpr vd
  obtain ⟨a,xa⟩ := (particle_span w kc two three pg.1 x).1
  exact ⟨a,b,xa,yb,aq_quad w gg cd
    (particle_reassociate w gg (gt x u a c xu xa uc) am_one_left)
    (particle_reassociate w gg gb am_one_left) am_one_left⟩

#print axioms particle_mixing_pull
#print axioms particle_mixing_signs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
