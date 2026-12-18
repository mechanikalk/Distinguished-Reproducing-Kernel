import RHLiftReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Equality in (5) after evaluation. Testing the same input twice
    forces an output and makes all its outputs agree in that direction. -/
theorem lift_equality :
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ↔
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) := by
  constructor
  · intro eq
    have self (k x : X) := (eq k x x).mp (fun _ _ => Iff.rfl)
    refine ⟨fun x => (self e x).imp (fun _ h => h.1),?_⟩
    intro k x y u v xu yv
    obtain ⟨i,_,allX⟩ := self k x
    constructor
    · intro same
      obtain ⟨j,xj,allY⟩ := (eq k x y).mp same
      exact fun t kt => (allX u xu t kt).symm.trans
        ((allX j xj t kt).trans (allY v yv t kt))
    intro same
    obtain ⟨j,_,allY⟩ := self k y
    exact (eq k x y).mpr ⟨u,xu,fun b yb t kt => (same t kt).trans
      ((allY v yv t kt).symm.trans (allY b yb t kt))⟩
  rintro ⟨total,all⟩ k x y
  constructor
  · intro same
    obtain ⟨u,xu⟩ := total x
    exact ⟨u,xu,fun v yv => (all k x y u v xu yv).mp same⟩
  rintro ⟨u,xu,h⟩
  obtain ⟨v,yv⟩ := total y
  exact (all k x y u v xu yv).mpr (h v yv)

/-- Recover the earlier, restricted forward test. -/
theorem lift_test (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v :=
  fun k x a u v _ _ xa xu av => ((lift_equality.mp eq).2 k x a u v xu av).mp xa

/-- Agreement on every live direction suffices even at a blank
    direction. Any individual test with a contact is itself live. -/
theorem lift_all (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ t, Contact.A Q e t) (run : Contact.Reproduce Q e)
    (back : ∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x)
    (h : ∀ t, ¬ Origin Q t → Contact.Agree Q t x y → Contact.Agree Q t u v)
    (eq : Contact.Agree Q k x y) : Contact.Agree Q k u v := by
  intro t kt
  have test (live : ¬ Origin Q t) : Q u t ↔ Q v t := by
    have inc := ((back k t).mp kt).resolve_left
      (fun full => live ((self_full sym loop run off back).mp full))
    exact h t live (inc x y eq) t (.inl (fun _ => Iff.rfl))
  exact ⟨fun ut => (test (fun z => z u (sym _ _ ut))).mp ut,
    fun vt => (test (fun z => z v (sym _ _ vt))).mpr vt⟩

/-- Derive the entire equality from a previously reconstructed motion.
    This direction also applies to the bilinear comparison plane. -/
theorem lift_from_motion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (back : ∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) (move : ∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e) :
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v := by
  obtain ⟨_,_,m,fy,ye⟩ := move
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    rot.2 f e fe e (frame_direction.mp (all f)) loop
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run (raw_projection sym loop whole)
  have cover := local_cover sym loop whole rot fe (fun x => (local_polar sym loop whole rot fe both x).mp)
  have step := local_step_of_motion sym loop whole rot fe both m fy ye
  obtain ⟨_,d,de,df,_⟩ := step.1 e
  have oe : LocalStep Q e f o e := ⟨d,de,df,local_origin sym loop zero rot fe⟩
  have slide := local_slide sym loop zero rot fe whole cover step oe
  refine lift_equality.mpr ⟨step.1,?_⟩
  intro k x y u v xu yv
  have rev (t : X) (live : ¬ Origin Q t) : Contact.Agree Q t x y ↔ Contact.Agree Q t u v :=
    (frame_directional sym).trans ((slide.toParallel.compare (x:=x) (y:=y) live ⟨u,xu,am_refl⟩ ⟨v,yv,am_refl⟩).trans
      (frame_directional sym).symm)
  exact ⟨lift_all sym loop off run back (fun t l => (rev t l).mp),
    lift_all sym loop off run back (fun t l => (rev t l).mpr)⟩

#print axioms lift_equality
#print axioms lift_test
#print axioms lift_all
#print axioms lift_from_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
