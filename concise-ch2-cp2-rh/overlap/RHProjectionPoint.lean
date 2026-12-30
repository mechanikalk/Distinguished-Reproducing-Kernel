import RHBareProjection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q : X → X → Prop}
variable {x y z i k t a b e f g u v d o w : X}

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
    ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
include bare

/-- If a row misses its own direction entirely, it is blank.
    A contact would put it on a projecting axis. There it must be
    detected, and every detection there belongs to its own direction. -/
theorem projection_self_blank :
    (∀ a, Contact.A Q k a → ¬ Q k a) ↔ Origin Q k := by
  refine ⟨?_,fun z a _ => z a⟩
  intro quiet t kt
  obtain ⟨e,f,i,ee,ek,fi,off⟩ := bare_cover bare kt
  apply bare_active bare ee fi off (k:=e) (fun h => h e (.inl (fun _ => Iff.rfl)) ee) ek kt
  intro a ea ka
  refine quiet a (.inr ?_) ka
  rintro ⟨b,kb,ab⟩
  have row := bare_meet bare ee fi off ek ea kb ab
  exact quiet a (.inl (fun j => (row j).symm)) ka

/-- The point law follows from simultaneous projection alone. -/
theorem projection_point (k x : X) :
    Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  refine ⟨fun h => ⟨.inl h,fun t _ => h t⟩,?_⟩
  rintro ⟨same|apart,agree⟩
  · exact same
  have blank : Origin Q k := (projection_self_blank bare).mp
    (fun a ka hit => apart ⟨a,hit,(agree a ka).mpr hit⟩)
  exact fun t => agree t (.inr (fun ⟨a,ka,_⟩ => blank a ka))

/-- Repeating the point test adds no new distinctions. -/
theorem projection_iteration :
    ∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k :=
  cancel_fixed (projection_point bare)

/-- Both slots coincide as rows before a chain of joint projections
    exactly when they do afterwards. For the reverse direction use
    the same projection with the first input repeated. -/
theorem projection_diagonal (link : ActiveLink Q x y u v) :
    Contact.Row Q x y ↔ Contact.Row Q u v := by
  apply link (Contact.Row Q)
  intro e ee f i fi off k r s a b active rs ea eb ra sb
  constructor
  · intro row
    exact bare_separate bare ee fi off active ea eb
      (fun t kt => (ra t kt).symm.trans ((row t).trans (sb t kt)))
  intro row
  have edge : ActiveLink Q r s a b :=
    fun _ good => good e ee f i fi off k r s a b active rs ea eb ra sb
  have twin : ActiveLink Q r r a b :=
    fun _ good => good e ee f i fi off k r r a b active (fun _ _ => Iff.rfl) ea eb ra
      (fun t kt => (ra t kt).trans (row t))
  exact bare_projection_cancel bare (active_join twin (active_rev edge))

#print axioms projection_self_blank
#print axioms projection_point
#print axioms projection_iteration
#print axioms projection_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
