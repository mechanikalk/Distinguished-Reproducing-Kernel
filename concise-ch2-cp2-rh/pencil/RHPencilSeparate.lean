import RHPencilAgreement

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live

variable (dec : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨ ∃ t, Q x t)
include dec

omit bare in
theorem pencil_axis : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  intro e x ee ex
  rcases dec e x ee ex with blank|⟨t,xt⟩
  · exact .inl blank
  exact .inr (live e x t ee ex xt)

/-- A positive entry at either point is enough to settle their
    equality. Checking both implications therefore gives whole rows. -/
theorem pencil_separate (ee : Q e e) (fi : Q f i)
    (off : ∀ a, Contact.A Q e a → ¬ Q f a) (jj : Q j j)
    (active : ¬ (∀ a, Contact.A Q e a → ¬ Q j a))
    (fr : Contact.Agree Q f r s) (jr : Contact.Agree Q j r s) :
    Contact.Row Q r s := by
  have nn := pencil_not_distinct bare live ee fi off jj active fr jr
  have axis := pencil_axis live dec
  intro t
  constructor
  · intro rt
    have sr := (overlap_compare bare axis rt s).resolve_right
      (fun no => nn (fun h => no (fun i => (h i).symm)))
    exact (sr t).mpr rt
  intro st
  exact ((overlap_compare bare axis st r).resolve_right nn t).mpr st

/-- At unit directions every simultaneous projection preserves and
    reflects agreement. Only rows on the axis need classification. -/
theorem pencil_agreement (ff : Q f f) (link : ActiveLink Q x y u v) :
    Contact.Agree Q f x y ↔ Contact.Agree Q f u v := by
  have axis := pencil_axis live dec
  apply link (Contact.Agree Q f)
  intro e ee j i ji off k r s a b active jr ea eb ra sb
  have edge : ActiveLink Q r s a b :=
    fun _ good => good e ee j i ji off k r s a b active jr ea eb ra sb
  have same := projection_diagonal bare edge
  rcases overlap_axis_compare bare axis ee ea eb with ab|ne
  · exact ⟨fun _ t _ => ab t,fun _ t _ => same.mpr ab t⟩
  have rs : ¬ Contact.Row Q r s := fun h => ne (same.mp h)
  constructor
  · intro fr t ft
    have silent : ∀ c, Contact.A Q e c → ¬ Q f c :=
      fun c ec fc => pencil_not_distinct bare live ee ji off ff
        (fun h => h c ec fc) jr fr rs
    exact ⟨fun ha => (pencil_miss bare live ff silent ea ft ha).elim,
           fun hb => (pencil_miss bare live ff silent eb ft hb).elim⟩
  intro ab
  have silent : ∀ c, Contact.A Q e c → ¬ Q f c :=
    fun c ec fc => ne (bare_separate bare ee ji off (k:=f) (fun h => h c ec fc) ea eb ab)
  have fj := (overlap_polar bare axis ee ff silent j).mpr off
  obtain ⟨_,_,p,h⟩ := overlap_reach live (bare_symmetric bare) ff fj ji
  exact fun t ft => jr t (local_incidence ((p.1.2.2 h t).mp (local_incidence ft)))

theorem pencil_agreement_live (fi : Q f i) (link : ActiveLink Q x y u v) :
    Contact.Agree Q f x y ↔ Contact.Agree Q f u v := by
  obtain ⟨e,ee,dir⟩ := overlap_cover bare (pencil_axis live dec) fi
  have transfer {r s : X} : Contact.Agree Q f r s ↔ Contact.Agree Q e r s :=
    ⟨fun h t et => h t ((dir t).mp et),fun h t ft => h t ((dir t).mpr ft)⟩
  exact transfer.trans ((pencil_agreement bare live dec ee link).trans transfer.symm)

/-- At any positive column of a proposed comparison, the testing
    direction lies on the column's axis and can therefore be classified.
    This extends the equality even to directions of unknown status. -/
theorem pencil_agreement_all (k : X) (link : ActiveLink Q x y u v) :
    Contact.Agree Q k x y ↔ Contact.Agree Q k u v := by
  have atColumn {b t : X} (kt : Contact.A Q k t) (bt : Q b t) :
      Contact.Agree Q k x y ↔ Contact.Agree Q k u v := by
    obtain ⟨e,ee,dir⟩ := overlap_cover bare (pencil_axis live dec) (bare_symmetric bare _ _ bt)
    rcases dec e k ee ((dir k).mpr (local_incidence kt)) with zero|⟨i,ki⟩
    · have all (c : X) : Contact.A Q k c := .inr (fun ⟨a,ka,_⟩ => zero a ka)
      have row {r s : X} : Contact.Agree Q k r s ↔ Contact.Row Q r s :=
        ⟨fun h a => h a (all a),fun h a _ => h a⟩
      exact row.trans ((projection_diagonal bare link).trans row.symm)
    exact pencil_agreement_live bare live dec ki link
  exact ⟨fun h t kt =>
      ⟨fun ut => ((atColumn kt ut).mp h t kt).mp ut,fun vt => ((atColumn kt vt).mp h t kt).mpr vt⟩,
    fun h t kt =>
      ⟨fun xt => ((atColumn kt xt).mpr h t kt).mp xt,fun yt => ((atColumn kt yt).mpr h t kt).mpr yt⟩⟩

#print axioms pencil_axis
#print axioms pencil_separate
#print axioms pencil_agreement
#print axioms pencil_agreement_live
#print axioms pencil_agreement_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
