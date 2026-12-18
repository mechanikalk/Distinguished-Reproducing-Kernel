import RHPolarContrastAt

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


/-- The positive scale forces the domain of the signed pairing even
    when a reading was supplied without a positivity condition. -/
theorem polar_contrast_domain (w : rw_marked Q e o f M D P)
    (diag : hs_pair Q e o sign e x e x d) (pc : ro_positive Q e o c)
    (cc : am_mul Q e o c c t) (td : am_mul Q e o t d e) :
    ro_positive Q e o d ∧ (sign = false → rball Q e o x) := by
  have pd := inverse_positive w (ro_times w pc pc cc) td
  refine ⟨pd,?_⟩
  rintro rfl
  exact (hs_ball w diag).mpr pd

/-- The compact table admits every radius. The partner admits exactly
    the open ball. Within the respective domains the diagonal, both
    signed readings and the positive scale are unique as points. -/
def PolarContrastLaws (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop) :=
  ∀ sign x, (sign = false → rball Q e o x) ↔
    ∃ d q t c, hs_pair Q e o sign e x e x d ∧ hs_read Q e o sign e x e o q t ∧
      (∀ a, hs_pair Q e o sign e x e x a ↔ a = d) ∧
      (∀ i j, hs_read Q e o sign e x e o i j ↔ i = q ∧ j = t) ∧
      (∀ b, ro_positive Q e o b → am_mul Q e o b b t → b = c) ∧
      PolarContrastAt Q e o f K L sign x d q t c

theorem polar_contrast_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    PolarContrastLaws Q e o f K L := by
  unfold PolarContrastLaws
  intro sign x
  constructor
  · intro inside
    obtain ⟨d,diag⟩ := hs_total w sign am_unit am_unit x x
    have pd : ro_positive Q e o d := by
      cases sign with
      | true => exact compact_positive w diag
      | false => exact (hs_ball w diag).mp (inside rfl)
    obtain ⟨q,t,read⟩ := radial_exists w (fun z => pd.2 (hs_unique w diag z))
    obtain ⟨c,pc,cc,_,unique⟩ := polar_contrast_scale w pin read diag pd
    refine ⟨d,q,t,c,diag,read,?_,hs_exact_read_unique w pin read,unique,
      polar_contrast_at w pin k' l' read diag pd pc cc⟩
    intro a
    exact ⟨fun g => pin (rw_exact pin (hs_axis w diag)) (hs_unique w g diag),
      fun h => h.symm ▸ diag⟩
  rintro ⟨d,q,t,c,diag,_,_,_,_,pc,cc,td,_⟩
  exact (polar_contrast_domain w diag pc cc td).2

/-- Both origin contrasts and their metric densities belong to one
    returned pair of tables from the contact datum. -/
theorem polar_contrast_node (h : Concise.ContactInput.datum Q) :
    ∃ e o f K L, rax_solution Q e K L ∧ Origin Q o ∧
      hs_member K L (PolarContrastLaws Q e o f K L) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact ⟨e,o,f,K,L,s,ra_origin w,(hs_member_rule s _).mp (polar_contrast_laws w pin k' l')⟩

#print axioms polar_contrast_domain
#print axioms PolarContrastLaws
#print axioms polar_contrast_laws
#print axioms polar_contrast_node
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
