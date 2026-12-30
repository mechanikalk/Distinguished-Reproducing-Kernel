import ParticleMetricPair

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

/-- At each probe the sum of the three columns is the same.
    Subtracting it from the scaled first column gives p at the
    first probe and zero at both others. These three readings
    identify the entire scaled section. -/
theorem particle_metric_lift (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (six : IntrinsicSum Q t t s) (lj : IntrinsicSum Q l s j)
    (st : am_mul Q e o s t j) (sl : am_mul Q e o s l u)
    (uv : IntrinsicSum Q u v p) (jv : IntrinsicSum Q j v o)
    (neg : IntrinsicSum Q e g o) (rs : Aligned Q e s) (rp : Aligned Q e p)
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (pc : PowerSpace Q e o K r C') (pu : PowerSpace Q e o K r U')
    (ax : A' x l) (ay : A' y t) (az : A' z t)
    (bx : B' x t) (by' : B' y l) (bz : B' z t)
    (cx : C' x t) (cy : C' y t) (cz : C' z l)
    (ux : U' x e) (uy : U' y o) (uz : U' z o) :
    Equivalent (SectionAdd Q (SectionScale Q e o s A')
      (SectionScale Q e o g (SectionAdd Q A' (SectionAdd Q B' C'))))
      (SectionScale Q e o p U') := by
  obtain ⟨scale,add⟩ := (particle_power_space w kc lp r).2.1
  obtain ⟨a,lt⟩ := (an_group w).reversible.toProbeSum.total l t
  have ta := an_swap w (particle_regroup w lt six lj)
  have gj := sign_mul w neg jv
  have sum := add _ _ pa (add _ _ pb pc)
  have diff := add _ _ (scale s _ rs pa) (scale g _ (ad_axis w gj) sum)
  exact unique _ _ p o o diff (scale p _ rp pu)
    ⟨u,v,⟨l,ax,sl⟩,⟨j,⟨l,s,ax,⟨t,t,bx,cx,six⟩,lj⟩,gj⟩,uv⟩
    ⟨j,v,⟨t,ay,st⟩,⟨j,⟨t,a,ay,⟨l,t,by',cy,lt⟩,ta⟩,gj⟩,jv⟩
    ⟨j,v,⟨t,az,st⟩,⟨j,⟨t,a,az,⟨t,l,bz,cz,an_swap w lt⟩,ta⟩,gj⟩,jv⟩
    ⟨e,ux,am_one_right w rp⟩ ⟨o,uy,am_zero_right w rp⟩ ⟨o,uz,am_zero_right w rp⟩

#print axioms particle_metric_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
