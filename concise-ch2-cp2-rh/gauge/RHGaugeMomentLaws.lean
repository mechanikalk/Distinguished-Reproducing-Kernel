import RHGaugeMomentRadial

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {sign : Bool}

variable {g h : X} {U V W Z : X × X}
variable {A B : (X × X) → (X × X) → Prop} {R : X → X → Prop}

/-- All skew generators admit the same trace rule, every affine skew
    generator uses the signed affine formula, and the canonical central
    actions have the radial reading on exactly their kernel domains. -/
def GaugeMomentLaws (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop) :=
  (∃ i, Turn Q e o i) ∧
  (∀ sign i A U d, Turn Q e o i → hs_defined Q e A →
    (∀ U V, A U V → Aligned Q e V.1) → GaugeSkew Q e o sign A →
    hs_form Q e o sign U U d → ¬ SameRow Q d o →
    ∃ m, am_star Q e o m m ∧
      (∀ z, GaugeMoment Q e o sign i A U z ↔ z = m) ∧
      ∀ z, (∃ p, CarrierTrace Q e o f (Chain (Projector Q e o sign U) A) p ∧
        am_mul Q e o i p z) ↔ z = m) ∧
  (∀ R, GaugeMomentPlaneSkew Q e o R →
    (∀ sign, GaugeSkew Q e o sign (GaugeMomentLift Q e o R)) ∧
    ∀ sign i x y d n a m, Turn Q e o i → R x y → hs_pair Q e o sign e x e x d →
      ap_value Q e o y x n → hs_sign Q o sign n a →
      (GaugeMoment Q e o sign i (GaugeMomentLift Q e o R) (e,x) m ↔
        ¬ SameRow Q d o ∧ ∃ b, am_mul Q e o i a b ∧ am_mul Q e o m d b)) ∧
  ∀ sign x, (sign = false → rball Q e o x) ↔ GaugeMomentRadial Q e o f K L sign x

theorem gauge_moment_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    GaugeMomentLaws Q e o f K L := by
  refine ⟨turn_exists w,?_,?_,?_⟩
  · intro sign i A U d hi all out sk uu nd
    obtain ⟨V,uv⟩ := all U (hs_args w uu).1
    obtain ⟨m,sm,exactAt⟩ := gauge_moment_exists w pin hi sk uv (out _ _ uv) uu nd
    refine ⟨m,sm,exactAt,?_⟩
    intro z
    exact (gauge_moment_trace w pin hi all out sk uu nd).symm.trans (exactAt z)
  · intro R sk
    exact ⟨gauge_moment_lift_skew w sk,fun _ _ _ _ _ _ _ _ _ => gauge_moment_affine w sk⟩
  intro sign x
  constructor
  · intro inside
    obtain ⟨_,_,_,_,diag,read,_,_,_,law⟩ := (polar_contrast_laws w pin k' l' sign x).mp inside
    exact gauge_moment_radial w pin diag read law
  rintro ⟨_,_,_,_,_,_,_,_,_,diag,_,_,_,_,_,_,_,pd,_⟩ rfl
  exact (hs_ball w diag).mpr pd

theorem gauge_moment_node (h : Concise.ContactInput.datum Q) :
    ∃ e o f K L, rax_solution Q e K L ∧ Origin Q o ∧
      hs_member K L (GaugeMomentLaws Q e o f K L) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact ⟨e,o,f,K,L,s,ra_origin w,(hs_member_rule s _).mp (gauge_moment_laws w pin k' l')⟩

#print axioms GaugeMomentLaws
#print axioms gauge_moment_laws
#print axioms gauge_moment_node
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
