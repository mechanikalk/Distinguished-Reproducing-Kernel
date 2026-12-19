import BranchPin

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {p : X}

/-- An empty shared row precludes every common contact. Otherwise
    normalize this point. Its self-reading singles out the output row
    even where the unnormalized contact problem has many solutions. -/
theorem branch_normal (w : rw_marked Q e o f M D P) (ee : Q e e)
    (atP : ∃ b, ap_value Q e o x p b ∧ ap_value Q e o y p b)
    (pin : ∀ t b, ap_value Q e o x t b → ap_value Q e o y t b → ap_value Q e o p t b) :
    ∃ a, ap_value Q e o p p a ∧
      ((Origin Q p ∧ ¬ ∃ t, Q x t ∧ Q y t) ∨
       (¬ SameRow Q a o ∧ ∃ t, am_mul Q e o a t p ∧ Q x t ∧ Q y t ∧
         ∀ u, am_mul Q e o a u p → SameRow Q t u)) := by
  obtain ⟨a,xp,yp⟩ := atP
  have pp := pin p a xp yp
  refine ⟨a,pp,?_⟩
  rcases ro_cases w a with zero|live
  · have blank := (am_is_zero w).mpr ((ah_anisotropic w pp).mp zero)
    refine .inl ⟨blank,?_⟩
    rintro ⟨t,xt,yt⟩
    exact blank t ((branch_entry w ee _ _).mpr (pin t e
      ((branch_entry w ee _ _).mp xt) ((branch_entry w ee _ _).mp yt)))
  obtain ⟨c,ca⟩ := ap_divide w pp.1 am_unit live
  obtain ⟨t,cp,_⟩ := am_total w (ad_axis w ca) p
  obtain ⟨z,at',_⟩ := am_total w pp.1 t
  have zp := am_congr w (am_compose w (aq_comm w ca pp.1) cp at') am_one_left am_refl am_refl
  have atp := am_move w at' am_refl am_refl zp
  have star := ah_symmetric w pp pp
  have get {i : X} (ip : ap_value Q e o i p a) : Q i t :=
    w.1 _ _ ((branch_entry w ee _ _).mpr (ap_linear w (ap_swap w ip star) cp ca))
  exact .inr ⟨live,t,atp,get xp,get yp,fun _ h => (am_cancel w live atp h).mpr am_refl⟩

#print axioms branch_normal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
