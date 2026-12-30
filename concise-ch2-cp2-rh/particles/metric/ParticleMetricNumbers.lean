import ParticleCyclicReturn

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

/-- Distribute the same six units as four plus two. The difference
    between the two products is itself a product of live entries,
    and subtracting one unit from six gives the successor of four. -/
theorem particle_metric_numbers (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e k) (twelve : am_mul Q e o t k l)
    (six : IntrinsicSum Q t t s) (neg : IntrinsicSum Q e g o) :
    am_mul Q e o r r k ∧ ∃ j u v p h,
      IntrinsicSum Q l s j ∧ am_mul Q e o s t j ∧ am_mul Q e o s l u ∧
      IntrinsicSum Q u v p ∧ IntrinsicSum Q j v o ∧ ¬ SameRow Q p o ∧
      Aligned Q e p ∧ IntrinsicSum Q s g h ∧ IntrinsicSum Q k e h ∧ ¬ SameRow Q h o ∧
      am_mul Q e o j t p := by
  have rr := (ri_double w two).mpr (az_rotate w three two four)
  have rt := (ri_double w two).mpr six
  have kr := particle_regroup w four (an_swap w three) six
  have axis := ad_axis w twelve
  have rk := an_sum_axis w axis am_unit four
  have rs := an_sum_axis w axis axis six
  obtain ⟨j,st,_⟩ := am_total w rs t
  obtain ⟨u,sl,_⟩ := am_total w rs l
  have ls := ad_right w (an_group w) kr (aq_comm w twelve rk) rt st
  have jk := am_compose w st twelve sl
  have rj := am_closed w st axis
  obtain ⟨p,jt,_⟩ := am_total w rj t
  obtain ⟨v,jv,_⟩ := (an_group w).inverse j
  have pj := ag_distrib w four jt (am_one_right w rj) jk
  have cr := rc_succ (count_one w) two
  have nt := roc_live w cr three
  have ns := aq_live w rt (ri_two_live w two) nt
  have np := aq_live w jt (aq_live w st ns nt) nt
  obtain ⟨h,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  have he := particle_regroup w ke two kr
  have nh := roc_live w (rc_succ (rc_succ cr three) four) ke
  exact ⟨rr,j,u,v,p,h,ls,st,sl,ro_back w pj jv,jv,np,am_closed w jt axis,ro_back w he neg,ke,nh,jt⟩

#print axioms particle_metric_numbers
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
