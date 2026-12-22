import ParticleProductTurn
import ParticleProductSelection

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

/-- The turn forced by comparing two reversals selects one order.
    The negative sign on odd orders prevents a proportional partner.
    In order two the recovered zero supplies the second blank. -/
theorem particle_product_double (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (turn : Turn Q e o i)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (other : ReverseReading K L Z')
    (rotate : ∀ x y, Z' x y ↔ ∃ z, R' x z ∧ am_mul Q e o i z y)
    (left : (∃ S' a, SectionSpan Q e o (fun _ => True) K S' ∧
      PartnerRead Q e o R' H' S' ∧ SectionRatio Q e o H' S' a))
    (right : (∃ S' a, SectionSpan Q e o (fun _ => True) K S' ∧
      PartnerRead Q e o Z' H' S' ∧ SectionRatio Q e o H' S' a)) :
    PowerSpace Q e o K o H' ∨ PowerSpace Q e o K r H' ∧ FrameZeros Q e o H' := by
  obtain ⟨h,gain⟩ := particle_product_turn w kc lp two three sh live rev cells other rotate left right
  obtain ⟨x,z,hx,nz⟩ := live
  obtain ⟨j,order,pow⟩ := (particle_phase_live w kc lp two three i h turn).mp
    ⟨H',x,z,⟨sh,gain⟩,hx,nz⟩
  have pj : PowerSpace Q e o K j H' :=
    ⟨sh,(particle_phase_grade w kc lp two three four turn order sh).mpr ⟨h,pow,gain⟩⟩
  obtain ⟨S',a,ss,partner,ratio⟩ := left
  obtain ⟨g,neg,_⟩ := (an_group w).inverse e
  rcases particle_partner_alternative w kc two three neg order with even|odd
  · rcases (particle_partner_sign w kc two three neg order).1.mp even with jo|jr
    · exact .inl ⟨sh,particle_power_rows w pj.2 jo⟩
    have ph : PowerSpace Q e o K r H' := ⟨sh,particle_power_rows w pj.2 jr⟩
    have root := particle_product_zero w kc two three ph
    have test := (particle_product_reverse w kc lp two three four ph ⟨x,z,hx,nz⟩ rev cells ss partner).1
    exact .inr ⟨ph,test.mpr ⟨root,a,ratio⟩⟩
  exact (particle_partner_odd w kc lp two three rev cells neg odd pj ss partner
    ⟨x,z,hx,nz⟩ ⟨a,ratio⟩).elim

theorem particle_product_even (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (keep : KeepsPartnerLine Q e o K L H') :
    PowerSpace Q e o K o H' ∨ PowerSpace Q e o K r H' ∧ FrameZeros Q e o H' := by
  obtain ⟨R',rev,cells⟩ := particle_reverse_exists w kc lp
  obtain ⟨i,turn⟩ := turn_exists w
  obtain ⟨j,_,ij,_⟩ := am_star_total w (turn_axis w turn)
  have unit : NormAt Q e o i e := ⟨j,ij,(turn_star w turn ij).2⟩
  obtain ⟨Z',other,both,rotate⟩ := particle_reverse_phase w kc lp rev cells unit
  exact particle_product_double w kc lp two three four sh live turn rev cells other rotate
    (keep R' rev cells) (keep Z' other both)

/-- Live constants have a single scalar line. -/
theorem particle_product_flat (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K o H') (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (ps : PowerSpace Q e o K o S') :
    ∃ a, SectionRatio Q e o H' S' a := by
  obtain ⟨x,z,hx,nz⟩ := live
  obtain ⟨i,ri,hi⟩ := (particle_block_complete w kc two three ph.1).1 ph.2
  obtain ⟨j,rj,sj⟩ := (particle_block_complete w kc two three ps.1).1 ps.2
  have ni : ¬ SameRow Q i o := fun io => nz (am_trans (am_rev (hi x z hx)) io)
  obtain ⟨a,ai⟩ := ap_divide w ri rj ni
  exact ⟨a,fun y b c hy sy => am_move w ai am_refl (hi y b hy) (sj y c sy)⟩

#print axioms particle_product_double
#print axioms particle_product_even
#print axioms particle_product_flat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
