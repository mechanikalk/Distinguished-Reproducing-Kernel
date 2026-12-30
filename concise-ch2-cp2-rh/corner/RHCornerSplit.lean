import RHCornerUnit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A silent sum with first input e supplies the perpendicular
    incidence itself, by retaining the intersection which gave the sum. -/
theorem corner_silent (ee : Q e e) (blank : Origin Q z)
    (h : CrossReading Q e f d e a z) :
    ∃ c, Q c e ∧ ∀ t, Contact.A Q d t → ¬ Q c t := by
  obtain ⟨_,_,_,_,c,_,_,ce,_,cz⟩ := h
  exact ⟨c,(ce e (.inl (fun _ => Iff.rfl))).mpr ee,fun t dt ct => blank t ((cz t dt).mp ct)⟩

/-- No decidability assumption on Q. Compute e ⊕ e, solve
    (e ⊕ e) ⊕ b = e, and inspect e ⊕ b. -/
theorem corner_split (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v) :
    Q d d ∨ ∃ c, Q c e ∧ ∀ t, Contact.A Q d t → ¬ Q c t := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have u : Contact.A Q e e := .inl (fun _ => Iff.rfl)
  have total {i} (ei : Contact.A Q e i) := diag_total r zero ee ff fe probe join de df u ei
  obtain ⟨a,dbl⟩ := total u
  rcases echo_cases sym norm ee a with empty|⟨s,as'⟩
  · exact .inr (corner_silent ee empty dbl)
  obtain ⟨b,ab⟩ := corner_right r zero ee ff fe probe join de df dbl.2.2.1 as' u ee
  obtain ⟨z,eb⟩ := total ab.2.1
  rcases echo_cases sym norm ee z with blank|⟨l,zl⟩
  · exact .inr (corner_silent ee blank eb)
  obtain ⟨v,ez⟩ := total eb.2.2.1
  have ve := diag_unique r both de df (assoc e b z a v eb dbl ez) ab
  exact .inl (corner_absorb r zero ee ff fe probe join both de df assoc zl
    (corner_name ez am_refl am_refl ve))

/-- The two outcomes are incompatible. This uses only association
    at e and the two projections of c. -/
theorem corner_exclusive (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (ce : Q c e) (dc : ∀ t, Contact.A Q d t → ¬ Q c t) :
    ¬ Q d d := by
  intro dd
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨t,ft,ct⟩ := echo_self sym norm zero ff (probe f c)
  obtain ⟨b,eb,tb⟩ := echo_project sym norm zero de (probe d t)
  have co : CrossReading Q e f d e b o :=
    ⟨.inl (fun _ => Iff.rfl),eb,.inr (fun ⟨s,_,os⟩ => zero s os),t,c,ft,tb,
      (frame_directional sym).mpr (rb_shift_meet sym ce ee),ct,
      fun s ds => ⟨fun h => (dc s ds h).elim,fun h => (zero s h).elim⟩⟩
  have dbl := (corner_cell r ee ff both de df).mp dd
  have other := assoc e b o e e co dbl (corner_one zero fe)
  exact zero e ((diag_unique r both de df other co e).mp ee)

theorem corner_iff (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v) :
    (∃ c, Q c e ∧ ∀ t, Contact.A Q d t → ¬ Q c t) ↔ ¬ Q d d :=
  ⟨fun ⟨_,ce,dc⟩ => corner_exclusive r zero ee ff fe probe both de df assoc ce dc,
   fun miss => (corner_split r zero ee ff fe probe join both de df assoc).resolve_left miss⟩

#print axioms corner_silent
#print axioms corner_split
#print axioms corner_exclusive
#print axioms corner_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
