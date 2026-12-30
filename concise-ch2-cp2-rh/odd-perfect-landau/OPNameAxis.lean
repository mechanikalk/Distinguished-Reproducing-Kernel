import OPPrimeCubeOrders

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

/-- Read a name by evaluation at one reference. Every old name
    still occurs as the value of its constant function. -/
def OPNames (Q : X → X → Prop) (e : X) (x y : X → X) : Prop := Q (x e) (y e)

theorem op_name_axis {k x : X → X} :
    Contact.A (OPNames Q e) k x ↔ Contact.A Q (k e) (x e) := by
  constructor
  · rintro (same|miss)
    · exact .inl (fun a => same (fun _ => a))
    exact .inr (fun ⟨a,ka,xa⟩ => miss ⟨fun _ => a,ka,xa⟩)
  rintro (same|miss)
  · exact .inl (fun a => same (a e))
  exact .inr (fun ⟨a,ka,xa⟩ => miss ⟨a e,ka,xa⟩)

theorem op_name_agree {k x y : X → X} :
    Contact.Agree (OPNames Q e) k x y ↔ Contact.Agree Q (k e) (x e) (y e) := by
  constructor
  · exact fun h t kt => h (fun _ => t) (op_name_axis.mpr kt)
  exact fun h t kt => h (t e) (op_name_axis.mp kt)

theorem op_name_quiet {k x : X → X} :
    (∀ t, Contact.A (OPNames Q e) k t → ¬ OPNames Q e x t) ↔
      ∀ u, Contact.A Q (k e) u → ¬ Q (x e) u := by
  constructor
  · exact fun h u ku => h (fun _ => u) (op_name_axis.mpr ku)
  exact fun h u ku => h (u e) (op_name_axis.mp ku)

/-- A comparison on old pairs gives one on all their names. -/
theorem op_name_link_down {x y u v : X → X}
    (h : ActiveLink (OPNames Q e) x y u v) : ActiveLink Q (x e) (y e) (u e) (v e) := by
  intro B good
  apply h (OPNames B e)
  intro a aa f j fj quiet k r s b c act rs ab ac rb sc
  exact good (a e) aa (f e) (j e) fj (op_name_quiet.mp quiet)
    (k e) (r e) (s e) (b e) (c e) (fun silent => act (op_name_quiet.mpr silent))
    (op_name_agree.mp rs) (op_name_axis.mp ab) (op_name_axis.mp ac)
    (op_name_agree.mp rb) (op_name_agree.mp sc)

#print axioms OPNames
#print axioms op_name_axis
#print axioms op_name_agree
#print axioms op_name_quiet
#print axioms op_name_link_down
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
