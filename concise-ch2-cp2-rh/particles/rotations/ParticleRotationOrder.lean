import ParticleMixingReturn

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

/-- The order of the cycle and the first area map can already
    be read from one output at the unit, even on quadratics. -/
theorem particle_rotation_order (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r H') (ih : SectionMove R' I' H')
    (kr : TableAction K R') (kt : TableAction K T')
    (gh : MotionGain Q e o T' H' e) (gi : MotionGain Q e o T' I' g)
    (ei : I' e i) (ni : ¬ SameRow Q i o) :
    ∃ x y, Chain R' T' e x ∧ Chain T' R' e y ∧ H' x i ∧ ¬ H' y i := by
  obtain ⟨u,eu⟩ := kr.total e
  obtain ⟨x,ux⟩ := kt.total u
  obtain ⟨v,ev⟩ := kt.total e
  obtain ⟨y,vy⟩ := kr.total v
  obtain ⟨p,xp⟩ := (particle_span w kc two three ph.1 x).1
  have ip := gh u x i p ux ((ih eu i).mp ei) xp
  refine ⟨x,y,⟨u,eu,ux⟩,⟨v,ev,vy⟩,particle_section_rows w kc ph.1 xp
    (am_congr w ip am_one_left am_refl am_refl),?_⟩
  intro yi
  exact an_distinct w neg (particle_action_cancel w ni am_one_left (gi e v i i ev ei ((ih vy i).mpr yi)))

/-- Observing the transported two-input table in one row already
    recovers the whole quadratic pullback, including all zero entries. -/
theorem particle_rotation_row
    (T' : X → X → Prop)
    (first : ∀ H', PowerSpace Q e o K r H' → Equivalent (OuterReading Q e o F' H' x) H')
    (ph : PowerSpace Q e o K r H') (pd : PowerSpace Q e o K r D') :
    (∀ a y v z, T' y v →
      (OuterReading Q e o F' D' a y z ↔ OuterReading Q e o F' H' a v z)) ↔ SectionMove T' D' H' := by
  constructor
  · intro all y v yv z
    exact ((first _ pd y z).symm.trans (all x y v z yv)).trans (first _ ph v z)
  intro pull a y v z yv
  constructor
  · rintro ⟨i,j,ai,yj,ij⟩
    exact ⟨i,j,ai,(pull yv j).mp yj,ij⟩
  rintro ⟨i,j,ai,vj,ij⟩
  exact ⟨i,j,ai,(pull yv j).mpr vj,ij⟩

#print axioms particle_rotation_order
#print axioms particle_rotation_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
