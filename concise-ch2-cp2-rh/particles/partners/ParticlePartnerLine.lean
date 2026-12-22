import ParticlePartnerSpan

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K : X → X → X → Prop}
variable {e o f a b g r t : X}
variable {R' F' G' H' : X → X → Prop}

/-- Compare the two section values at each point by one common scalar. -/
def SectionRatio (Q : X → X → Prop) (e o : X) (F' G' : X → X → Prop) (a : X) : Prop :=
  ∀ x b c, F' x b → G' x c → am_mul Q e o a b c

/-- When a partner lies on the same section line, repeating the pairing
    acts there by the norm of the first ratio. One live value suffices.
    Its adjoint forces a live value at the partner point for cancellation. -/
theorem particle_partner_ratio (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (all : ∀ x, ∃ y, R' x y)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (fg : PartnerRead Q e o R' F' G') (gh : PartnerRead Q e o R' G' H')
    (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o)
    (ratio : SectionRatio Q e o F' G' a) (square : SectionRatio Q e o F' H' b) :
    NormAt Q e o a b := by
  obtain ⟨x,z,fz,nz⟩ := live
  obtain ⟨y,xy⟩ := all x
  obtain ⟨u,gu⟩ := (particle_span w kc two three sg x).1
  obtain ⟨v,fv⟩ := (particle_span w kc two three sf y).1
  obtain ⟨p,gp⟩ := (particle_span w kc two three sg y).1
  obtain ⟨q,hq⟩ := (particle_span w kc two three sh y).1
  have zp := fg x y z p xy fz gp
  have uq := gh x y u q xy gu hq
  have az := ratio x z u fz gu
  have av := ratio y v p fv gp
  have nv := fun vo => nz ((aq_star_zero w zp).mp ((am_zero w av).mpr (.inr vo)))
  obtain ⟨A,rA,star,_,_⟩ := am_star_total w (ad_axis w az)
  obtain ⟨_,Ap,_⟩ := am_total w rA p
  have eq := am_star_congr w (particle_grade_star_mul w star zp az Ap) uq am_refl
  obtain ⟨_,prod,_⟩ := am_total w (ad_axis w az) A
  have act := am_compose w (aq_comm w prod rA) av (am_move w Ap am_refl am_refl eq)
  have same := particle_action_cancel w nv act (square y v q fv hq)
  exact ⟨A,star,am_move w prod am_refl am_refl same⟩

/-- Adding the unit to a norm gives a live positive row. -/
theorem particle_partner_no_minus (w : rw_marked Q e o f M D₀ P)
    (neg : IntrinsicSum Q e g o) (norm : NormAt Q e o a g) : False :=
  (ro_rise w (ro_diag w (norm_pair_axis w norm)) (ro_unit w) (an_swap w neg)).2 am_refl

#print axioms SectionRatio
#print axioms particle_partner_ratio
#print axioms particle_partner_no_minus
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
