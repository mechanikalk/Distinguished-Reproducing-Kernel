import RHStableSides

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
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live


/-- A positive entry at one end of the test is enough to turn matching
    absences on that direction into double-negated agreement. -/
theorem stable_unit_read (kk : Q k k)
    (miss : ∀ t, Contact.A Q k t → (¬ Q x t ↔ ¬ Q y t)) :
    ¬ ¬ Contact.Agree Q k x y := by
  intro no
  have quiet : ∀ t, Contact.A Q k t → ¬ Q x t :=
    fun t kt xt => (miss t kt).mpr (fun yt =>
      no (pencil_agree_hit bare live kk kt xt yt)) xt
  exact no (fun t kt => ⟨fun xt => (quiet t kt xt).elim,
    fun yt => ((miss t kt).mp (quiet t kt) yt).elim⟩)

/-- The complete list of absent entries determines all positive
    entries of the row, with no prior classification of the point. -/
theorem stable_absence (hit : ∃ a b, Q a b) :
    Contact.Row Q x y ↔ ∀ t, (¬ Q x t ↔ ¬ Q y t) := by
  obtain ⟨e,f,ee,ff,off,_⟩ := bare_unit bare hit
  refine ⟨fun h t => ⟨fun no yt => no ((h t).mpr yt),fun no xt => no ((h t).mp xt)⟩,?_⟩
  intro miss
  exact (stable_separation bare live ee ff off ee (fun h => h e (.inl am_refl) ee)).mpr
    ⟨stable_unit_read bare live ff (fun t _ => miss t),
     stable_unit_read bare live ee (fun t _ => miss t)⟩

theorem stable_direction (k : X) (hit : ∃ a b, Q a b) :
    (¬ ¬ Contact.Agree Q k x y) ↔ ∀ t, Contact.A Q k t → (¬ Q x t ↔ ¬ Q y t) := by
  constructor
  · exact fun h t kt => ⟨fun nx yt => h (fun eq => nx ((eq t kt).mpr yt)),
      fun ny xt => h (fun eq => ny ((eq t kt).mp xt))⟩
  intro miss no
  have blank : Origin Q k := by
    intro i ki
    obtain ⟨_,jj,dir⟩ := pencil_cover bare live ki
    exact stable_unit_read bare live jj (fun t jt => miss t ((dir t).mp jt))
      (fun h => no (fun t kt => h t ((dir t).mpr kt)))
  have row : Contact.Row Q x y := (stable_absence bare live hit).mpr
    (fun t => miss t (.inr (fun ⟨i,ki,_⟩ => blank i ki)))
  exact no (fun t _ => row t)

/-- Use exactly the addition relation in the cubic equation. Two
    outputs of the same increment preserve and reflect agreement of
    absent entries. No witness for total addition is used. -/
theorem stable_add (hit : ∃ a b, Q a b) :
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    ∀ a x y u v, add a x y → add a u v →
      (Contact.Row Q x u ↔ Contact.Row Q y v) ∧
      ∀ k, (∀ t, Contact.A Q k t → (¬ Q x t ↔ ¬ Q u t)) ↔
        (∀ t, Contact.A Q k t → (¬ Q y t ↔ ¬ Q v t)) := by
  rintro add a x y u v ⟨o,zero,l⟩ ⟨w,blank,r⟩
  have nn : ¬ ¬ ActiveLink Q x y u v := by
    intro no
    have ow : Contact.Row Q o w :=
      fun t => ⟨fun ot => (zero t ot).elim,fun wt => (blank t wt).elim⟩
    have go (edge : ActiveLink Q o a w a) : False :=
      no (active_join (active_rev l) (active_join edge r))
    have z : Origin Q a := by
      intro t at'
      obtain ⟨_,_,_,zo,edge,_⟩ := (bare o a t).mp at'
      exact go (projection_rename edge (fun h => zo t ((h t).mp at')) ow am_refl)
    obtain ⟨e,f,ee,ff,off,_⟩ := bare_unit bare hit
    apply go
    exact fun _ good => good e ee f f ff off e o a w a
      (fun miss => miss e (.inl am_refl) ee)
      (fun t _ => ⟨fun ot => (zero t ot).elim,fun at' => (z t at').elim⟩)
      (.inr (fun ⟨t,_,wt⟩ => blank t wt)) (.inr (fun ⟨t,_,at'⟩ => z t at'))
      (fun t _ => ow t) (fun _ _ => Iff.rfl)
  constructor
  · exact ⟨fun xu => stable_row bare (fun no => nn (fun link => no (stable_cancel bare link xu))),
      fun yv => stable_row bare (fun no => nn (fun link =>
        no (stable_cancel bare (projection_flip link) yv)))⟩
  intro k
  apply (stable_direction bare live k hit).symm.trans
  apply Iff.trans _ (stable_direction bare live k hit)
  exact ⟨fun h no => nn (fun link => (stable_sides bare live k link).mp h no),
         fun h no => nn (fun link => (stable_sides bare live k link).mpr h no)⟩

#print axioms stable_unit_read
#print axioms stable_absence
#print axioms stable_direction
#print axioms stable_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
