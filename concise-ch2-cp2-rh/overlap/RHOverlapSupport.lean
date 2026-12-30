import RHOverlapColumn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (axis : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)

include axis in
theorem overlap_populated : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a :=
  fun e x t ee ex xt => (axis e x ee ex).resolve_left (fun z => z t xt)

theorem overlap_reach (axis : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) (sym : ∀ x y, Q x y → Q y x)
    (ee : Q e e) (ex : Contact.A Q e x) (xt : Q x t) :
    ∃ H G, Contact.Paired Q H G ∧ H e x := by
  obtain ⟨_,m,all⟩ := axis e x t ee ex xt
  exact overlap_move sym ex m (all Q (views_self Q))

include axis in
theorem overlap_axis_decide (ee : Q e e) (ex : Contact.A Q e x) : Origin Q x ∨ ∃ t, Q x t := by
  rcases axis e x ee ex with z|⟨T,_,all⟩
  · exact .inl z
  obtain ⟨t,xt,_⟩ := all Q (views_self Q)
  exact .inr ⟨t,xt⟩

include bare axis in
theorem overlap_cover (xt : Q x t) :
    ∃ e, Q e e ∧ ∀ a, Contact.A Q e a ↔ Contact.A Q x a := by
  obtain ⟨e,_,_,ee,ex,_⟩ := bare_cover bare xt
  obtain ⟨_,_,p,m⟩ := overlap_reach (overlap_populated axis) (bare_symmetric bare) ee ex xt
  exact ⟨e,ee,fun a => ⟨fun ea => local_incidence ((p.1.2.2 m a).mp (local_incidence ea)),
    fun xa => local_incidence ((p.1.2.2 m a).mpr (local_incidence xa))⟩⟩

variable (units : ∀ e f, Q e e → Q f f →
      (∀ a, Contact.A Q e a → ¬ Q f a) ∨ ∃ a, Contact.A Q e a ∧ Q f a)

include bare axis units in
/-- Only an incidence decision is required between two units.
    The comparison with any other live row follows by transport. -/
theorem overlap_support (xt : Q x t) (ki : Q k i) :
    (∀ a, Contact.A Q k a → ¬ Q x a) ∨ ∃ a, Contact.A Q k a ∧ Q x a := by
  obtain ⟨e,ee,dir⟩ := overlap_cover bare axis ki
  obtain ⟨g,_,_,gg,gx,_⟩ := bare_cover bare xt
  obtain ⟨_,_,p,m⟩ := overlap_reach (overlap_populated axis) (bare_symmetric bare) gg gx xt
  rcases units e g ee gg with quiet|⟨a,ea,ga⟩
  · left
    intro b kb xb
    obtain ⟨a,ab⟩ := p.2.1.2.1 b
    exact quiet a ((p.2.1.2.2 ab e).mpr ((dir b).mpr kb)) ((p.2.2 m ab).mpr xb)
  obtain ⟨b,ab⟩ := p.2.1.1 a
  exact .inr ⟨b,(dir b).mp ((p.2.1.2.2 ab e).mp ea),(p.2.2 m ab).mp ga⟩

include bare axis units in
/-- The projection equation carries the decision from the target
    axis back to the original pair. No decision for an arbitrary
    row, or for the existence of a nonblank table, is needed. -/
theorem overlap_decide (ee : Q e e) (x : X) : Origin Q x ∨ ∃ t, Q x t := by
  obtain ⟨o,d,_,zero,link,_⟩ := (bare x e e).mp ee
  let B := fun r s => Q s s → Origin Q r ∨ ∃ t, Q r t
  have same : B x e ↔ B d o := by
    apply link
    intro g gg f i fi off k r s a b active rs ga _ ra _
    refine ⟨fun _ _ => overlap_axis_decide axis gg ga,?_⟩
    intro _ ss
    rcases overlap_support bare axis units ss fi with quiet|⟨t,ft,st⟩
    · have go : Contact.Agree Q f o r := fun t ft =>
        ⟨fun ot => (zero t ot).elim,fun rt => (quiet t ft ((rs t ft).mp rt)).elim⟩
      have origin : Contact.A Q g o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
      have row := bare_project bare gg fi off active go origin ga ra
      rcases overlap_axis_decide axis gg ga with z|⟨t,at'⟩
      · exact .inl (fun t rt => z t ((row t).mp rt))
      exact .inr ⟨t,(row t).mpr at'⟩
    exact .inr ⟨t,(rs t ft).mpr st⟩
  exact same.mpr (fun oo => (zero o oo).elim) ee

include bare axis units in
theorem overlap_support_all (ee : Q e e) (x : X) :
    (∀ a, Contact.A Q e a → ¬ Q x a) ∨ ∃ a, Contact.A Q e a ∧ Q x a := by
  rcases overlap_decide bare axis units ee x with z|⟨t,xt⟩
  · exact .inl (fun a _ => z a)
  exact overlap_support bare axis units xt ee

#print axioms overlap_populated
#print axioms overlap_reach
#print axioms overlap_axis_decide
#print axioms overlap_cover
#print axioms overlap_support
#print axioms overlap_decide
#print axioms overlap_support_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
