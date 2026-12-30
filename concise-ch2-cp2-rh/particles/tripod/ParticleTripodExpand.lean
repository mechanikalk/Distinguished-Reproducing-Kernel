import ParticleTripodPoint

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

/-- The endpoint columns read three times the pure squares. Derive
    the expansion of the measured section without dividing by three. -/
theorem particle_tripod_expand (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (ce : QuadraticColumn Q e o K r e A') (cf : QuadraticColumn Q e o K r f B')
    (pd : PowerSpace Q e o K r D') (fg : SectionProduct Q e o F' G' D')
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o) :
    Equivalent (SectionAdd Q (SectionScale Q e o c (SectionAdd Q A' B'))
      (SectionScale Q e o t D')) (SectionScale Q e o t H') := by
  have space := particle_power_space w kc lp r
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  have add := space.2.1.2
  have scale := space.2.1.1
  refine particle_tripod_equal w kc two three
    (add _ _ (scale c _ rc (add _ _ ce.1 cf.1)) (scale t _ rt pd)) (scale t _ rt ph) ?_
  intro x
  obtain ⟨a,b,i,j,k,xa,xb,aa,ab,bb,block⟩ := particle_tripod_point w x
  obtain ⟨_,dx⟩ := (particle_span w kc two three pd.1 x).1
  have dj := particle_section_rows w kc pd.1 dx (am_congr w
    (fg x a b _ ((first x a).mpr xa) ((second x b).mpr xb) dx) ab am_refl am_refl)
  have sum := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,ik⟩ := sum i k
  obtain ⟨q,cp,_⟩ := am_total w rc p
  obtain ⟨h,qj⟩ := sum q j
  obtain ⟨_,ti,_⟩ := am_total w rt i
  obtain ⟨_,tj,_⟩ := am_total w rt j
  obtain ⟨_,tk,_⟩ := am_total w rt k
  obtain ⟨_,tp,_⟩ := am_total w rt p
  obtain ⟨_,tq,_⟩ := am_total w rt q
  obtain ⟨_,th,_⟩ := am_total w rt h
  have ai := particle_metric_value w kc two three ce xa aa ti
  have bk := particle_metric_value w kc two three cf xb bb tk
  have hit := particle_tripod_read w kc ph rc fit block ik cp qj
  exact ⟨_,⟨_,_,⟨_,⟨_,_,ai,bk,ag_distrib w ik ti tk tp⟩,raq_cross w tp cp tq⟩,
    ⟨j,dj,tj⟩,ag_distrib w qj tq tj th⟩,⟨h,hit,th⟩⟩

#print axioms particle_tripod_expand
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
