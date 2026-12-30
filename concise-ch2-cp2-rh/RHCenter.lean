import Reconstruction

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

variable {K L : X → X → X → Prop}

/-- Unit norm is equivalent to central action on both selected tables. -/
theorem unit_central_both (w : rw_marked Q e o f M D P)
    (k : ∀ i j b, K i j b ↔ ac_compact Q e o i j b)
    (l : ∀ i j b, L i j b ↔ ac_partner Q e o i j b)
    (cm : am_star Q e o c m) :
    am_mul Q e o c m e ↔ hs_central K (am_mul Q e o c) ∧ hs_central L (am_mul Q e o c) := by
  have s := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k,l⟩)
  constructor
  · intro unit
    have act : hs_central K (am_mul Q e o c) :=
      hs_phase_central w k l cm unit (fun _ _ => Iff.rfl)
    exact ⟨act,(hs_central_both s _).mp act⟩
  rintro ⟨act,_⟩
  have ce := am_one_right w (am_star_axis w cm)
  have cc := (hs_action_linear w k l act.1).1 ce ce (ap_scalar w am_unit)
  obtain ⟨_,prod,_⟩ := am_total w (am_star_axis w cm) m
  exact am_move w prod am_refl am_refl
    (ap_unique w (hs_pair_product w (am_star_rev w cm) prod) cc)

#print axioms unit_central_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
