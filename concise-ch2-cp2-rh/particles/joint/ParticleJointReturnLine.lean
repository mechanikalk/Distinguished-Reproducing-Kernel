import ParticleJointRead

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

/-- Pull an arbitrary joint reading back to the reference line.
    The nonzero transport multiplier divides its ratio to the reference,
    giving one ratio at all outputs of the common motion. -/
theorem particle_joint_return_line (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (sj : SectionSpan Q e o (fun _ => True) K J')
    (kt : TableAction K T') (lt : TableAction L T')
    (na : ¬ SameRow Q a o)
    (ratio : ∀ x y u v, T' x y → H' x u → J' y v → am_mul Q e o a u v)
    (matching : ∀ F' G', SectionMove T' F' G' → ∀ p,
      TraceGain Q e o R' S' F' p ↔ TraceGain Q e o U' V' G' p)
    (axis : ∀ I', JointMode Q e o K R' S' r r I' → ∃ p, SectionRatio Q e o H' I' p) :
    ∀ I', JointMode Q e o K U' V' r r I' → ∃ p, SectionRatio Q e o J' I' p := by
  intro I' mode
  obtain ⟨F',pf,pull⟩ := particle_space_pull (particle_power_space w kc lp r) kt lt mode.1
  have move : SectionMove T' F' I' := fun {x y} xy z => pull x y z xy
  obtain ⟨p,read⟩ := axis F' ⟨pf,(matching F' I' move r).mpr mode.2⟩
  obtain ⟨t,et⟩ := kt.total e
  obtain ⟨u,hu⟩ := (particle_span w kc two three sh e).1
  obtain ⟨v,jv⟩ := (particle_span w kc two three sj t).1
  obtain ⟨z,fz⟩ := (particle_span w kc two three pf.1 e).1
  obtain ⟨b,ba⟩ := ap_divide w (ad_axis w (ratio e t u v et hu jv)) (ad_axis w (read e u z hu fz)) na
  refine ⟨b,?_⟩
  intro y c d jy iy
  obtain ⟨x,xy⟩ := kt.onto y
  obtain ⟨i,hx⟩ := (particle_span w kc two three sh x).1
  exact particle_reassociate w ba (ratio x y i c xy hx jy) (read x i d hx ((move xy d).mpr iy))

#print axioms particle_joint_return_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
