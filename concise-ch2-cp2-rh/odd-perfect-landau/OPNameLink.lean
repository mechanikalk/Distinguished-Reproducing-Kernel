import OPNameViews

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- One projection makes a comparison constant on all names of
    each endpoint pair. This constancy is itself invariant under
    projection, and a link to a blank row forces it at both ends. -/
theorem op_name_link_up (e : X) (x y : X → X) (d o : X)
    (hit : Q (y e) t) (blank : Origin Q o) (link : ActiveLink Q (x e) (y e) d o) :
    ActiveLink (OPNames Q e) x y (fun _ => d) (fun _ => o) := by
  intro B good
  let C (r s : X) := B (fun _ => r) (fun _ => s)
  let H (r s : X) := ∀ u v : X → X, u e = r → v e = s → (B u v ↔ C r s)
  have step : ∀ a, Q a a → ∀ f j, Q f j → (∀ t, Contact.A Q a t → ¬ Q f t) →
      ∀ k r s b c, ¬ (∀ t, Contact.A Q a t → ¬ Q k t) → Contact.Agree Q f r s →
        Contact.A Q a b → Contact.A Q a c → Contact.Agree Q k r b → Contact.Agree Q k s c →
          (C r s ↔ C b c) ∧ H r s ∧ H b c := by
    intro a aa f j fj quiet k r s b c act rs ab ac rb sc
    have move : ∀ u v m n : X → X, u e = r → v e = s → m e = b → n e = c → (B u v ↔ B m n) := by
      intro u v m n ur vs mb nc
      subst r
      subst s
      subst b
      subst c
      exact good (fun _ => a) aa (fun _ => f) (fun _ => j) fj (op_name_quiet.mpr quiet)
        (fun _ => k) u v m n (fun silent => act (op_name_quiet.mp silent))
        (op_name_agree.mpr rs) (op_name_axis.mpr ab) (op_name_axis.mpr ac)
        (op_name_agree.mpr rb) (op_name_agree.mpr sc)
    have base := move (fun _ => r) (fun _ => s) (fun _ => b) (fun _ => c) rfl rfl rfl rfl
    exact ⟨base,fun u v ur vs => (move u v (fun _ => b) (fun _ => c) ur vs rfl rfl).trans base.symm,
      fun m n mb nc => (move (fun _ => r) (fun _ => s) m n rfl rfl mb nc).symm.trans base⟩
  have HC := link C (fun a aa f j fj quiet k r s b c act rs ab ac rb sc =>
    (step a aa f j fj quiet k r s b c act rs ab ac rb sc).1)
  have HH := link H (by
    intro a aa f j fj quiet k r s b c act rs ab ac rb sc
    have both := (step a aa f j fj quiet k r s b c act rs ab ac rb sc).2
    exact ⟨fun _ => both.2,fun _ => both.1⟩)
  have forced := link (fun r s => Origin Q s → H r s) (by
    intro a aa f j fj quiet k r s b c act rs ab ac rb sc
    have both := (step a aa f j fj quiet k r s b c act rs ab ac rb sc).2
    exact ⟨fun _ _ => both.2,fun _ _ => both.1⟩)
  have target := forced.mp (fun origin => (origin t hit).elim) blank
  exact (HH.mpr target x y rfl rfl).trans HC

/-- In the forward direction symmetry lets the last name be the first. -/
theorem op_name_entries (e : X) (entries : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
    ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) :
    ∀ x k t, OPNames Q e k t ↔ ∃ o d z, Origin (OPNames Q e) o ∧
      ActiveLink (OPNames Q e) x k d o ∧ ActiveLink (OPNames Q e) d o x z ∧
        OPNames Q e t z := by
  intro x k t
  constructor
  · intro kt
    obtain ⟨o,d,_,zero,left,_⟩ := (entries (x e) (k e) (t e)).mp kt
    have up := op_name_link_up e x k d o (t := t e) kt zero left
    exact ⟨fun _ => o,fun _ => d,k,fun y => zero (y e),up,active_rev up,
      bare_symmetric entries (k e) (t e) kt⟩
  rintro ⟨o,d,z,zero,left,right,tz⟩
  exact (entries (x e) (k e) (t e)).mpr ⟨o e,d e,z e,fun a => zero (fun _ => a),
    op_name_link_down left,op_name_link_down right,tz⟩

#print axioms op_name_link_up
#print axioms op_name_entries
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
