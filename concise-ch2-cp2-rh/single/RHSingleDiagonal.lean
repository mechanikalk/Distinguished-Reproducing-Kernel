import RHSingleUnit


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
theorem single_double (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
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
  obtain ⟨n,inv⟩ := single_inverse sym flat reg target split resolve zero ee law eq quiet de df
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

/-- If a perpendicular reference contacts itself, no joint contact
    d of the two units can contact itself. Otherwise the unit is
    fixed by adding itself. Composition at its inverse would give
    two distinct outputs at the blank. -/
theorem single_corner (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (ff : Q f f)
    (de : Q d e) (df : Q d f) : ¬ Q d d := by
  intro dd
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    reach_quiet sym flat reg ff quiet fb (.inl am_refl) (sym _ _ eb)
  have rule := law f d quiet de df
  have fixed : CrossReading Q e f d e e e :=
    ⟨.inl am_refl,.inl am_refl,.inl am_refl,f,d,.inl am_refl,
      reach_read sym flat de (.inl am_refl) (sym _ _ df) (sym _ _ de),
      reach_read sym flat ee (.inl am_refl) de ee,
      reach_read sym flat ff (.inl am_refl) df ff,
      reach_read sym flat de (.inl am_refl) dd (sym _ _ de)⟩
  obtain ⟨n,inv⟩ := single_inverse sym flat reg target split resolve zero ee law eq quiet de df
  have collapse := (rule d e n o e o de inv fixed).mp inv
  have oe := reach_unique sym flat reg target zero ee fe rule o o e collapse (corner_one zero fe)
  exact zero e ((oe e).mpr ee)

/-- Produce an actual live point missing its own contact.
    A common reading supplies a joint point or a forbidden double
    silence. No finite search or classical choice is needed. -/
theorem single_missing (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) :
    ∃ x y, Q x y ∧ ¬ Q x x := by
  obtain ⟨f,s,fs,same⟩ := eq e o
  have quiet (b : X) (eb : Contact.A Q e b) (fb : Q f b) : False :=
    reach_quiet sym flat reg ee (fun t ft et => zero t ((same t ft).mp et))
      eb (.inl am_refl) (sym _ _ fb)
  rcases reach_contact sym resolve f f with ff|miss
  · obtain ⟨h,t,ht,agree⟩ := eq e f
    rcases resolve h e with ⟨d,hd,ed⟩|⟨b,z,eb⟩
    · have de := sym _ _ ed
      have df := sym _ _ ((agree d hd).mp ed)
      exact ⟨d,e,de,single_corner sym flat reg target split resolve zero ee law eq quiet ff de df⟩
    have silent (i : X) (hi : Contact.A Q h i) (ei : Q e i) := z i ((eb i hi).mp ei)
    have miss (i : X) (ei : Contact.A Q e i) (hi : Q h i) :=
      reach_quiet sym flat reg ee silent ei (.inl am_refl) (sym _ _ hi)
    have other (i : X) (fi : Contact.A Q f i) (hi : Q h i) :=
      reach_quiet sym flat reg ff (fun l hl fl => silent l hl ((agree l hl).mpr fl))
        fi (.inl am_refl) (sym _ _ hi)
    exact (single_double sym flat reg target split resolve zero ee law eq quiet fs ht other miss).elim
  exact ⟨f,s,fs,miss⟩

/-- The converse requires no composition, marked unit or motion. -/
theorem single_split (sym : ∀ x y, Q x y → Q y x)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (bad : ∃ x y, Q x y ∧ ¬ Q x x) :
    ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t := by
  obtain ⟨x,j,xj,no⟩ := bad
  obtain ⟨v,xv,hit⟩ := report_internal (cancel_fixed point) resolve xj
  rcases xv with row|off
  · exact (no ((row x).mp (sym _ _ hit))).elim
  exact ⟨x,v,j,x,xj,sym _ _ hit,off⟩

#print axioms single_double
#print axioms single_corner
#print axioms single_missing
#print axioms single_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
