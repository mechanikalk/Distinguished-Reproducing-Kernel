import RHReachUnit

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


/-- A live point cannot be silent at both e and a live f silent
    there. A hypothetical common hit with e would realize the
    reading (blank, blank, unit). Composing at the inverse makes
    blank and unit the same row. Both auxiliary hits enter only
    inside a proof of False. -/
theorem reach_double (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (fs : Q f s) (xt : Q x t)
    (silent : ∀ b, Contact.A Q f b → ¬ Q x b) (miss : ∀ b, Contact.A Q e b → ¬ Q x b) : False := by
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    reach_quiet sym flat reg fs quiet fb (.inl am_refl) (sym _ _ eb)
  apply reach_off sym flat reg target fs quiet (.inl am_refl) (.inl am_refl) fs ee
  right
  rintro ⟨d,fd,ed⟩
  have de := sym _ _ ed
  have df := sym _ _ fd
  obtain ⟨n,inv⟩ := reach_inverse sym flat reg target bad resolve zero ee law eq quiet de df
  have rule := law f d quiet de df
  apply reach_off sym flat reg target xt miss (.inl am_refl) (.inl am_refl) xt ee
  right
  rintro ⟨k,xk,ek⟩
  have ke := sym _ _ ek
  have blank (i : X) : Contact.A Q i o := .inr (fun ⟨j,_,oj⟩ => zero j oj)
  have id : CrossReading Q e f k n o n :=
    ⟨inv.2.1,blank e,inv.2.1,o,n,blank f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
      fun i fi => ⟨fun ni => (reach_quiet sym flat reg ee fe inv.2.1 fi ni).elim,
        fun oi => (zero i oi).elim⟩,fun _ _ => Iff.rfl⟩
  have flip : CrossReading Q e f k o o e :=
    ⟨blank e,blank e,.inl am_refl,o,x,blank f,fun _ _ => Iff.rfl,
      fun i ei => ⟨fun xi => (miss i ei xi).elim,fun oi => (zero i oi).elim⟩,
      fun i fi => ⟨fun xi => (silent i fi xi).elim,fun oi => (zero i oi).elim⟩,
      reach_read sym flat ke (.inl am_refl) xk ek⟩
  have oe := reach_unique sym flat reg target zero ee fe rule n o e inv
    ((rule k n o n o e ke id inv).mp flip)
  exact zero e ((oe e).mpr ee)

/-- The live points silent at a live silent reference f are
    exactly those on the marked direction. -/
theorem reach_polar (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (fs : Q f s) (xt : Q x t) :
    Contact.A Q e x ↔ ∀ b, Contact.A Q f b → ¬ Q x b := by
  constructor
  · exact fun ex b fb xb => reach_quiet sym flat reg fs quiet fb ex (sym _ _ xb)
  intro silent
  rcases resolve e x with ⟨a,ea,xa⟩|⟨u,z,xu⟩
  · exact reach_axis sym flat reg target bad resolve zero ee law quiet fs silent ea xa
  exact (reach_double sym flat reg target bad resolve zero ee law eq quiet fs xt silent
    (fun b eb xb => z b ((xu b eb).mp xb))).elim

/-- Resolve a common reading with any live point on the marked
    direction. Silence forces both points onto that direction. -/
theorem reach_fork (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) (ea : Contact.A Q e a) (ai : Q a i) (xt : Q x t) :
    (∃ j, Q a j ∧ Q x j) ∨ Contact.A Q e x := by
  obtain ⟨f,s,fs,same⟩ := eq a x
  rcases resolve f a with ⟨b,fb,ab⟩|⟨u,z,au⟩
  · exact .inl ⟨b,ab,(same b fb).mp ab⟩
  have quiet (b : X) (fb : Contact.A Q f b) (ab : Q a b) := z b ((au b fb).mp ab)
  have miss (b : X) (eb : Contact.A Q e b) (hit : Q f b) :=
    reach_quiet sym flat reg ai quiet ((flat _ _ _ _ ee ai ea b).mp eb)
      (.inl am_refl) (sym _ _ hit)
  exact .inr ((reach_polar sym flat reg target bad resolve zero ee law eq miss fs xt).mpr
    (fun b fb xb => quiet b fb ((same b fb).mpr xb)))

#print axioms reach_double
#print axioms reach_polar
#print axioms reach_fork
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
