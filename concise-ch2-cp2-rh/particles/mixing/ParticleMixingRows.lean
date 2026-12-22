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

/-- One live table landing anywhere in the first row preserves both
    linear axes. No restriction on the target quadratic is used here. -/
theorem particle_mixing_axes (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pf : PowerSpace Q e o K e F') (fx : F' x e)
    (kt : TableAction K T') (ph : PowerSpace Q e o K r H') (pc : PowerSpace Q e o K r C')
    (ei : H' e i) (ni : ¬ SameRow Q i o) :
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    let diagonal := fun (T' : X → X → Prop) =>
      ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧
        MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
    carries T' F' H' F' C' → diagonal T' := by
  intro carries diagonal hit
  have basis := particle_primitive_basis w
  obtain ⟨u,xu⟩ := kt.total x
  obtain ⟨v,ev⟩ := kt.total e
  obtain ⟨s,us⟩ := (particle_span w kc two three pf.1 u).1
  obtain ⟨_,ft⟩ := particle_shared_gain w kc two three pf pf ph pc xu ev fx us ei ni hit
  have flip := ap_swap w basis.2.2.2 am_star_zero
  have blank : ∀ z, T' f z → F' z o := by
    intro z fz
    obtain ⟨b,zb⟩ := (particle_span w kc two three pf.1 z).1
    have sb := ft f z o b fz ((first f o).mpr flip) zb
    exact particle_section_rows w kc pf.1 zb ((am_zero w sb).mpr (.inr am_refl))
  obtain ⟨z,fz⟩ := kt.total f
  obtain ⟨lin,_⟩ := hs_action_linear w kc lp kt
  have zz := lin fz fz basis.2.2.1
  have nz : ¬ SameRow Q z o := fun zo => basis.1 ((ah_anisotropic w zz).mpr zo)
  have ne : ¬ SameRow Q e o := basis.1
  have ze := (first z o).mp (blank z fz)
  have other : ∀ y, T' e y → G' y o := by
    intro y ey
    obtain ⟨_,cy⟩ := (particle_primitive_perp w nz ne ze y).mp (lin fz ey flip)
    exact (second y o).mpr (ap_linear w basis.2.2.2 cy (am_zero_right w (ad_axis w cy)))
  have swap : PlaneFrame Q e o e f e := ⟨basis.1,basis.2.2.1,basis.2.1,flip⟩
  obtain ⟨a,na,fa⟩ := particle_center_axis w kc lp basis first kt blank
  obtain ⟨b,nb,gb⟩ := particle_center_axis w kc lp swap second kt other
  exact ⟨a,b,na,nb,fa,gb⟩

/-- An inverse gain on the second graph compensates the first one
    on the complete table, including vanishing entries. -/
theorem particle_mixing_compensate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pf : PowerSpace Q e o K e F')
    (gain : MotionGain Q e o T' F' a) (ab : am_mul Q e o a b e)
    (pd : PowerSpace Q e o K r D')
    (pull : SectionMove T' H' D') :
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    PowerSpace Q e o K r (SectionScale Q e o b D') ∧
      carries T' F' H' F' (SectionScale Q e o b D') := by
  intro carries
  have ba := am_reverse w ab
  have rb := ad_axis w ba
  refine ⟨(particle_power_space w kc lp r).2.1.1 b _ rb pd,?_⟩
  intro x u y v xu yv z
  constructor
  · rintro ⟨i,j,xi,yj,ij⟩
    obtain ⟨c,uc⟩ := (particle_span w kc two three pf.1 u).1
    obtain ⟨d,bj,_⟩ := am_total w rb j
    exact ⟨c,d,uc,⟨j,(pull yv j).mp yj,bj⟩,aq_quad w ab ij (gain _ _ _ _ xu xi uc) bj am_one_left⟩
  rintro ⟨c,d,uc,⟨j,vj,bj⟩,cd⟩
  obtain ⟨i,xi⟩ := (particle_span w kc two three pf.1 x).1
  exact ⟨i,j,xi,(pull yv j).mpr vj,aq_quad w ba cd
    (particle_reassociate w ba (gain _ _ _ _ xu xi uc) am_one_left)
    (particle_reassociate w ab bj am_one_left) am_one_left⟩

#print axioms particle_mixing_axes
#print axioms particle_mixing_compensate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
