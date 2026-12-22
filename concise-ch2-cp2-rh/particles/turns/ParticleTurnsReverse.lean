import ParticleTurnsPair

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

/-- A quadratic which reproduces its partner carries its area
    output through the pinned reversal. No inverse on names is needed. -/
theorem particle_turns_reverse (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (rev : ReverseReading K L Z') (cells : ∀ x y, Z' x y → K x y e ∧ L x y e)
    (pin : Z' e f)
    (ph : PowerSpace Q e o K r H') (partner : PartnerRead Q e o Z' H' H')
    (xu : Z' x u) (yv : Z' y v) (xy : AreaOutput Q e o f H' x y) :
    AreaOutput Q e o f H' u v := by
  intro l
  obtain ⟨s,m,sm,ml⟩ := particle_partner_onto w kc lp rev cells l
  obtain ⟨z,i,j,k,b,p,xs,xi,sj,zk,ys,ib,pj⟩ := xy s
  obtain ⟨q,zq⟩ := rev.1 z
  obtain ⟨I,ui⟩ := (particle_span w kc two three ph.1 u).1
  obtain ⟨J,mj⟩ := (particle_span w kc two three ph.1 m).1
  obtain ⟨C,qc⟩ := (particle_span w kc two three ph.1 q).1
  obtain ⟨B,_,bb,_⟩ := am_star_total w (wa_aligned w ys)
  have vm := particle_turns_conjugate w kc lp neg rev cells pin yv sm ys bb
  obtain ⟨D,step⟩ := (an_group w).reversible.toProbeSum.total I B
  obtain ⟨E,last⟩ := (an_group w).reversible.toProbeSum.total D J
  have pd := ap_star_add w (partner x u i I xu xi ui) bb ib step
  have ke := ap_star_add w pd (partner s m j J sm sj mj) pj last
  have ec := am_star_congr w ke (partner z q k C zq zk qc) am_refl
  have um := (particle_reverse_linear w kc lp rev).1 xu sm zq xs
  exact ⟨q,I,J,C,B,D,(ag_rows w am_refl ml am_refl).mp um,ui,
    particle_partner_input w kc ph.1 mj ml,qc,wa_compat w vm am_refl ml am_refl,
    step,(ag_rows w am_refl am_refl ec).mp last⟩

#print axioms particle_turns_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
