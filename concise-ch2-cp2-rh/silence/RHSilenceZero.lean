import RHCornerProject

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

/-- The two perpendicular directions can also be recovered from
    the older row-separation condition. A live second mark suffices. -/
theorem silence_perp (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fs : Q f s)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) :
    ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have ef (t : X) (et : Contact.A Q e t) (ft : Q f t) :=
    echo_quiet sym norm ee fe et (.inl am_refl) (sym _ _ ft)
  intro x
  exact ⟨⟨fun ex _ ft => echo_quiet sym norm ee fe ex ft,
    fun miss => echo_silent r zero fs ee ef probe (fun a b h g => both a b g h) miss⟩,
    ⟨fun fx _ et => echo_quiet sym norm fs ef fx et,
     fun miss => echo_silent r zero ee fs fe probe both miss⟩⟩

/-- The right blank leaves the first value unchanged, even if
    different points could have the same two marked readings. -/
theorem silence_zero (zero : Origin Q o)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (ea : Contact.A Q e a) : CrossReading Q e f d a o a := by
  have blank (k : X) : Contact.A Q k o :=
    .inr (fun h => Exists.elim h (fun t g => zero t g.2))
  exact ⟨ea,blank e,ea,o,a,blank f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
    fun t ft => ⟨fun h => ((perp a).1.mp ea t ft h).elim,fun h => (zero t h).elim⟩,
    fun _ _ => Iff.rfl⟩

theorem silence_value (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (de : Q d e) (df : Q d f)
    (h : CrossReading Q e f d a o u) : Contact.Row Q a u := by
  obtain ⟨ea,_,eu,t,x,ft,to',xa,xt,xu⟩ := h
  have fo : Contact.A Q f o := .inr (fun h => Exists.elim h (fun i g => zero i g.2))
  have row := echo_separate sym norm (sym _ _ df) ft fo to'
  have ex := (perp x).1.mpr (fun i fi hi => zero i ((row i).mp ((xt i fi).mp hi)))
  have ax := echo_separate sym norm ee ex ea xa
  have ux := echo_separate sym norm (sym _ _ de) ex eu xu
  exact fun i => (ax i).symm.trans (ux i)

/-- Associate at the blank. Two outputs u,v for the same e + a
    give a reading u + 0 = v, whence the outputs have equal rows. -/
theorem silence_unique (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (a u v : X) (h : CrossReading Q e f d e a u) (g : CrossReading Q e f d e a v) :
    Contact.Row Q u v :=
  silence_value sym norm zero ee perp de df
    (assoc a o a u v (silence_zero zero perp h.2.1) h g)

#print axioms silence_perp
#print axioms silence_zero
#print axioms silence_value
#print axioms silence_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
