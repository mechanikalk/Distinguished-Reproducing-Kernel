import RHEchoRead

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

/-- Realize two readings at once. The result Z lets the same proof
    handle actual positive witnesses and double negation. -/
theorem echo_cross {Z : Prop} (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (zero : Origin Q o) (et : Q e t) (fs : Q f s) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (((∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∀ t, Contact.A Q k t → ¬ Q x t) → Z) → Z)
    (join : ∀ a b, ¬ Contact.A Q a b → ((∃ t, Q a t ∧ Q b t) → Z) → Z)
    (x y : X) (next : (∃ z, Contact.Agree Q e x z ∧ Contact.Agree Q f y z) → Z) : Z := by
  apply probe e x
  intro first
  apply probe f y
  intro second
  rcases first with ⟨a,ea,xa⟩|miss
  · rcases second with ⟨b,fb,yb⟩|none
    · apply join a b (echo_off sym p et fe ea fb (sym _ _ xa) (sym _ _ yb))
      rintro ⟨z,az,bz⟩
      exact next ⟨z,echo_read sym p et ea xa (sym _ _ az),echo_read sym p fs fb yb (sym _ _ bz)⟩
    obtain ⟨z,ez,xz⟩ := echo_self sym p zero et (.inl ⟨a,ea,xa⟩)
    exact next ⟨z,xz,fun i fi => ⟨fun h => (none i fi h).elim,
      fun h => (echo_quiet sym p et fe ez fi h).elim⟩⟩
  obtain ⟨z,fz,yz⟩ := echo_self sym p zero fs second
  exact next ⟨z,fun i ei => ⟨fun h => (miss i ei h).elim,
    fun h => (echo_quiet sym p et fe ei fz (sym _ _ h)).elim⟩,yz⟩

/-- Build every vertex of the unit diagram using ordinary projection
    and joint readings. The two marks need only be live and orthogonal. -/
theorem echo_diagram {Z : Prop} (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (zero : Origin Q o) (et : Q e t) (fs : Q f s) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (((∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∀ t, Contact.A Q k t → ¬ Q x t) → Z) → Z)
    (join : ∀ a b, ¬ Contact.A Q a b → ((∃ t, Q a t ∧ Q b t) → Z) → Z)
    (x : X) (next : (∃ u, LocalStep Q e f x u) → Z) : Z := by
  apply join e f (echo_off sym p et fe (.inl (fun _ => Iff.rfl)) (.inl (fun _ => Iff.rfl)) et fs)
  rintro ⟨d,ed,fd⟩
  have de := sym _ _ ed
  have df := sym _ _ fd
  apply probe e x
  intro first
  obtain ⟨a,ea,xa⟩ := echo_self sym p zero et first
  apply probe d a
  intro second
  obtain ⟨b,fb,ab⟩ := echo_project sym p zero df second
  apply echo_cross sym p zero et fs fe probe join d b
  rintro ⟨c,dc,bc⟩
  apply probe d c
  intro third
  obtain ⟨r,er,cr⟩ := echo_project sym p zero de third
  apply echo_cross sym p zero et fs fe probe join r x
  rintro ⟨u,ru,xu⟩
  exact next ⟨u,d,de,df,xu,a,b,c,r,ea,xa,fb,ab,
    (dc e (.inl (fun _ => Iff.rfl))).mp de,bc,er,fun i di => (cr i di).symm,
    fun i ei => (ru i ei).symm⟩

#print axioms echo_cross
#print axioms echo_diagram
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
