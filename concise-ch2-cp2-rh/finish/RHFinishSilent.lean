import RHRereadJoint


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


/-- Only compare two completed evaluations. Specializing at the
    blank forces a point over the unit with silent second reading
    to represent the unit. -/
theorem finish_fix (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a u y, Q k e → CrossReading Q e f d e a u → Contact.Agree Q e y u →
      (∀ b, Contact.A Q f b → ¬ Q y b) → (Q k y ↔ Q e u))
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (fs : Q f s) (xe : Q x e)
    (silent : ∀ b, Contact.A Q f b → ¬ Q x b) : Contact.Row Q x e := by
  apply single_pin sym flat reg split resolve ee xe
  intro k ke
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    reach_quiet sym flat reg fs quiet fb (.inl am_refl) (sym _ _ eb)
  apply (reach_contact sym resolve x k).resolve_right
  intro no
  apply reach_off sym flat reg target ee fe (.inl am_refl) (.inl am_refl) ee fs
  right
  rintro ⟨d,ed,fd⟩
  exact no ((law f d quiet (sym _ _ ed) (sym _ _ fd) k o e x ke (corner_one zero fe)
    (reach_read sym flat ee (.inl am_refl) xe ee) silent).mpr ee)

/-- Equalize d with the blank. Its silent reference must see the
    unit, otherwise d is the unit but also meets a silent point.
    The resulting witness is the only inverse needed here. -/
theorem finish_inverse (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a u y, Q k e → CrossReading Q e f d e a u → Contact.Agree Q e y u →
      (∀ b, Contact.A Q f b → ¬ Q y b) → (Q k y ↔ Q e u))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (de : Q d e) (df : Q d f) :
    ∃ n, CrossReading Q e f d e n o := by
  obtain ⟨k,t,kt,same⟩ := eq d o
  have silent (b : X) (kb : Contact.A Q k b) (db : Q d b) := zero b ((same b kb).mp db)
  rcases resolve e k with ⟨i,ei,ki⟩|⟨a,z,ka⟩
  · obtain ⟨x,kx,ex⟩ := reg _ _ _ _ (sym _ _ ki) ee (local_incidence ei)
    have xo : Contact.Agree Q d x o := fun b db =>
      ⟨fun xb => (reach_quiet sym flat reg de silent db kx (sym _ _ xb)).elim,fun ob => (zero b ob).elim⟩
    obtain ⟨u,fu,xu⟩ := reach_self sym flat reg resolve target (sym _ _ df) x
    obtain ⟨n,en,un⟩ := reach_project sym flat reg resolve de u
    exact ⟨n,.inl am_refl,en,.inr (fun ⟨j,_,oj⟩ => zero j oj),u,x,fu,un,
        reach_read sym flat ee (.inl am_refl) (sym _ _ ex) ee,xu,xo⟩
  have row := finish_fix sym flat reg target split resolve zero ee law
    (fun b eb kb => z b ((ka b eb).mp kb)) kt de silent
  exact (quiet e (.inl am_refl) (sym _ _ ((row f).mp df))).elim

/-- A live row cannot be invisible from both axes. The two final
    answers on the same contact would be positive and negative. -/
theorem finish_double (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a u y, Q k e → CrossReading Q e f d e a u → Contact.Agree Q e y u →
      (∀ b, Contact.A Q f b → ¬ Q y b) → (Q k y ↔ Q e u))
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
  obtain ⟨n,inv⟩ := finish_inverse sym flat reg target split resolve zero ee law eq quiet de df
  have rule := law f d quiet de df
  apply reach_off sym flat reg target xt miss (.inl am_refl) (.inl am_refl) xt ee
  right
  rintro ⟨k,xk,ek⟩
  have ke := sym _ _ ek
  have xo : Contact.Agree Q e x o :=
    fun i ei => ⟨fun hit => (miss i ei hit).elim,fun hit => (zero i hit).elim⟩
  exact zero e (sym _ _ ((rule k n o x ke inv xo silent).mp (sym _ _ xk)))

#print axioms finish_fix
#print axioms finish_inverse
#print axioms finish_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
