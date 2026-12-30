import ParticleOrbitReturn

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

/-- Normalize a quadratic by its nonblank leading coefficient.
    If u c = a, p c = b and h + h = p, take a recovered square
    root d of h² − u. At s + h = d the full reading vanishes. -/
theorem particle_product_root (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (ra : Aligned Q e a) (rb : Aligned Q e b)
    (rc : Aligned Q e c) (nc : ¬ SameRow Q c o) :
    ∃ s, Aligned Q e s ∧ RayValue Q e o s a b c o o := by
  have group := an_group w
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨u,uc⟩ := ap_divide w rc ra nc
  obtain ⟨p,pc⟩ := ap_divide w rc rb nc
  have rr := an_sum_axis w am_unit am_unit two
  obtain ⟨h,hr⟩ := ap_divide w rr (ad_axis w pc) (ri_two_live w two)
  have rh := ad_axis w hr
  have half := (ri_double w two).mp (aq_comm w hr rr)
  obtain ⟨H,hh,_⟩ := am_total w rh h
  obtain ⟨D,uD⟩ := group.reversible.onto u H
  obtain ⟨d,rd,dd⟩ := rr_root w (az_diff_axis w (ad_axis w uc) (am_closed w hh rh) uD)
  obtain ⟨s,hs⟩ := group.reversible.onto h d
  have rs := az_diff_axis w rh rd hs
  obtain ⟨S,ss,_⟩ := am_total w rs s
  obtain ⟨_,sh,_⟩ := am_total w rs h
  obtain ⟨B,sp,_⟩ := am_total w rs p
  have rS := am_closed w ss rs
  obtain ⟨T,rT,sum,_⟩ := ah_sum w rS (am_closed w sp (ad_axis w pc))
  have step := an_swap w hs
  have square := az_expand w step step dd ss sh (aq_comm w sh rh) hh
    (ag_distrib w half sh sh sp) sum
  have cancel := az_difference w (an_swap w square) (zero D).2 (an_swap w uD)
  obtain ⟨i,sc,_⟩ := am_total w rS c
  obtain ⟨j,sb,_⟩ := am_total w rs b
  obtain ⟨_,tc,_⟩ := am_total w rT c
  have ij := ad_right w group sum sc (am_compose w sp pc sb) tc
  have blank := ad_right w group cancel tc uc am_zero_left
  obtain ⟨g,ai⟩ := group.reversible.toProbeSum.total a i
  exact ⟨s,rs,S,i,o,g,b,j,ss,sc,am_zero_right w rS,ai,(zero b).2,sb,
    particle_regroup w ai ij (an_swap w blank)⟩

#print axioms particle_product_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
