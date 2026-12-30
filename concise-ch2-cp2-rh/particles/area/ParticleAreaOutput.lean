import ParticleTripodReturn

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

/-- Read the change in a section on adding a second input.
    The first argument of the area is the unknown output. -/
def AreaOutput (Q : X → X → Prop) (e o f : X) (H' : X → X → Prop) (x u : X) : Prop :=
  ∀ y, ∃ z a b c d p, IntrinsicSum Q x y z ∧ H' x a ∧ H' y b ∧ H' z c ∧
    wa Q e f o u y d ∧ IntrinsicSum Q a d p ∧ IntrinsicSum Q p b c

/-- The output is determined as soon as it exists. -/
theorem particle_area_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (xu : AreaOutput Q e o f H' x u)
    (xv : AreaOutput Q e o f H' x v) : SameRow Q u v := by
  have law := an_group w
  have compare : ∀ y, ∃ d, wa Q e f o u y d ∧ wa Q e f o v y d := by
    intro y
    obtain ⟨z,a,b,c,d,p,xy,xa,yb,zc,uy,ad,pb⟩ := xu y
    obtain ⟨Z,A,B,C,D,E,xy',xA,yB,zC,vy,aD,eb⟩ := xv y
    have ac := particle_section_single w kc two three ph.1 xA xa
    have bc := particle_section_single w kc two three ph.1 yB yb
    have cc := particle_section_single w kc two three ph.1 zC
      (particle_partner_input w kc ph.1 zc (law.single xy xy'))
    have ep := law.cancel (an_swap w ((ag_rows w am_refl bc cc).mp eb)) (an_swap w pb) am_refl
    exact ⟨d,uy,wa_compat w vy am_refl am_refl
      (law.cancel ((ag_rows w ac am_refl ep).mp aD) ad am_refl)⟩
  obtain ⟨a,uf,vf⟩ := compare f
  obtain ⟨b,ue,ve⟩ := compare e
  obtain ⟨_,bb,_⟩ := law.inverse b
  exact frame_separates w (particle_primitive_basis w) (wa_read w uf) (wa_read w vf)
    (wa_other w (wa_flip w ue bb)) (wa_other w (wa_flip w ve bb))

#print axioms AreaOutput
#print axioms particle_area_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
