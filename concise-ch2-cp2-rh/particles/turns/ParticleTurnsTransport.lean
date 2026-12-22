import ParticleClosureReturn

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

/-- If a shared motion multiplies the area by D and the quadratic
    by D a, pulling its area output across that motion leaves gain a. -/
theorem particle_turns_transport (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R')
    (det : ∀ x y u v i j, R' x u → R' y v → wa Q e f o x y i →
      am_mul Q e o D i j → wa Q e f o u v j)
    (ph : PowerSpace Q e o K r H') (ra : Aligned Q e a)
    (Da : am_mul Q e o D a c) (gain : MotionGain Q e o R' H' c) :
    ∀ x y u v, AreaOutput Q e o f H' x y → R' x u → R' y v →
      ∀ z, AreaOutput Q e o f H' u z → am_mul Q e o a v z := by
  intro x y u v xy xu yv z uz
  obtain ⟨p,av,_⟩ := am_total w ra v
  have up : AreaOutput Q e o f H' u p := by
    intro l
    obtain ⟨s,sl⟩ := ck.onto l
    obtain ⟨q,i,j,k,b,h,xs,xi,sj,qk,ys,ib,hj⟩ := xy s
    obtain ⟨m,qm⟩ := ck.total q
    obtain ⟨I,uI⟩ := (particle_span w kc two three ph.1 u).1
    obtain ⟨J,lJ⟩ := (particle_span w kc two three ph.1 l).1
    obtain ⟨N,mN⟩ := (particle_span w kc two three ph.1 m).1
    have ci := gain x u i I xu xi uI
    have cj := gain s l j J sl sj lJ
    have ck' := gain q m k N qm qk mN
    obtain ⟨B,cb,_⟩ := am_total w (ad_axis w ci) b
    obtain ⟨A,ch,_⟩ := am_total w (ad_axis w ci) h
    obtain ⟨F,Db,_⟩ := am_total w (ad_axis w Da) b
    have vl := det y s v l b F yv sl ys Db
    have aF := particle_reassociate w (aq_comm w Da ra) Db cb
    exact ⟨m,I,J,N,B,A,(hs_action_linear w kc lp ck).2.2.1 xu sl qm xs,uI,lJ,mN,
      wa_scale w vl av aF,ag_distrib w ib ci cb ch,ag_distrib w hj ch cj ck'⟩
  exact am_move w av am_refl am_refl (particle_area_unique w kc two three ph up uz)

/-- The determinant always has its own inverse. No ratio or
    alignment is supplied by the statement of a gain. -/
theorem particle_turns_ratio (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R')
    (norm : NormAt Q e o D e)
    (det : ∀ x y u v i j, R' x u → R' y v → wa Q e f o x y i →
      am_mul Q e o D i j → wa Q e f o u v j)
    (ph : PowerSpace Q e o K r H') (gain : MotionGain Q e o R' H' c) :
    ∃ a, am_mul Q e o D a c ∧ ∀ x y u v, AreaOutput Q e o f H' x y → R' x u → R' y v →
      ∀ z, AreaOutput Q e o f H' u z → am_mul Q e o a v z := by
  obtain ⟨y,ey⟩ := ck.total e
  obtain ⟨i,ei⟩ := (particle_span w kc two three ph.1 e).1
  obtain ⟨j,yj⟩ := (particle_span w kc two three ph.1 y).1
  have rc := ad_axis w (gain e y i j ey ei yj)
  obtain ⟨u,Du,prod⟩ := norm
  obtain ⟨a,uc,_⟩ := am_total w (am_star_axis w (am_star_rev w Du)) c
  have Da := particle_reassociate w prod uc am_one_left
  exact ⟨a,Da,particle_turns_transport w kc lp two three ck det ph (am_closed w uc rc) Da gain⟩

#print axioms particle_turns_transport
#print axioms particle_turns_ratio
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
