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

/-- Test the measured values themselves at all three probes. The
    two outer weights sum to minus one in either order. -/
theorem particle_mixing_thirds (w : rw_marked Q e o f M D₀ P)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (gap : IntrinsicSum Q e l p) (dp : IntrinsicSum Q d p e) (dl : IntrinsicSum Q d l o)
    (sum : ∃ c, IntrinsicSum Q l l c ∧ IntrinsicSum Q p c o)
    (rm : Aligned Q e m) (rn : Aligned Q e n) :
    Blend Q e o e e e o p l p o e ∧ Blend Q e o m e n o p l p o g ∧
      Blend Q e o n e m o p l p o g := by
  have law := an_group w
  have add := law.reversible.toProbeSum.total
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨c,ll,pc⟩ := sum
  obtain ⟨h,lp⟩ := add l p
  have hd := an_unique w (az_rotate w ll lp (an_swap w pc)) (an_swap w dl)
  have ld := (ag_rows w am_refl am_refl hd).mp lp
  obtain ⟨u,pp⟩ := add p p
  have ul := an_swap w (az_rotate w ld pp dp)
  obtain ⟨v,pv⟩ := law.reversible.onto p o
  have gl := az_rotate w (an_swap w neg) gap (zero l).1
  have vl := az_rotate w (an_swap w pv) (an_swap w gl) (zero g).1
  obtain ⟨a,ma,_⟩ := am_total w rm p
  obtain ⟨b,nb,_⟩ := am_total w rn p
  have ab := ad_right w law mn ma nb (sign_mul w neg pv)
  exact ⟨⟨p,l,p,o,u,l,am_one_left,am_one_left,am_one_left,am_zero_left,pp,(zero l).2,ul⟩,
    ⟨a,l,b,o,v,l,ma,am_one_left,nb,am_zero_left,ab,(zero l).2,vl⟩,
    ⟨b,l,a,o,v,l,nb,am_one_left,ma,am_zero_left,an_swap w ab,(zero l).2,vl⟩⟩

#print axioms particle_mixing_thirds
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
