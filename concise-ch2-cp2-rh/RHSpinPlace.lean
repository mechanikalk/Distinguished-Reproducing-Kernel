import RHSpinNames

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


/-- All names of the second direction are silent at the first. -/
theorem spin_other_quiet (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (fe : sx_quiet Q f e)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t) (fb : Contact.A Q f b) : sx_quiet Q e b := by
  rcases reach b fb with z|⟨_,_,p,h⟩
  · exact fun t _ => z t
  exact oc_quiet sym p h (spin_reciprocal sym loop run fe)

/-- A point silent along e agrees everywhere with its projection onto f. -/
theorem spin_other_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (fe : sx_quiet Q f e)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (project : ∀ x, ∃ b, Contact.A Q f b ∧ Contact.Agree Q f x b)
    (ej : sx_quiet Q e j) : Contact.A Q f j := by
  obtain ⟨b,fb,jb⟩ := project j
  have z := spin_other_quiet sym loop run fe reach fb
  have eq' : Same Q e b j := fun t et =>
    ⟨fun h => (z t et h).elim,fun h => (ej t et h).elim⟩
  have row := lift_two_axes eq b j ((frame_directional sym).mpr eq') (fun t ft => (jb t ft).symm)
  exact frame_direction.mpr (am_along (frame_direction.mp fb) row)

/-- Prescribe the first and second directional readings independently.
    Apply a forward change to b which carries the blank to a. -/
theorem spin_place (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (fe : sx_quiet Q f e)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b) :
    ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b := by
  obtain ⟨o,zero,oe⟩ := spin_blank sym loop run eq fe
  obtain ⟨_,m,oa⟩ := lift_leave sym loop run zero (lift_step sym eq) oe (frame_direction.mp ea)
  obtain ⟨x,bx⟩ := m.1 b
  have z := spin_other_quiet sym loop run fe reach fb
  have bo : Same Q e b o := fun t et =>
    ⟨fun h => (z t et h).elim,fun h => (zero t h).elim⟩
  exact ⟨x,(frame_directional sym).mpr (m.2.1 (fun h => h e loop) bx oa bo),
    (frame_directional sym).mpr (fun t ft => (m.2.2 bx t ft).symm)⟩

/-- Matching at e and at the next mark determines the entire row.
    Thus there is at most one answer, allowing several names per row. -/
theorem spin_unique (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (p : sc_pair Q H G) (fj : H f j)
    (first : Contact.Match Q u e v e) (second : Contact.Match Q u j v j) :
    Contact.Row Q u v := by
  have reachJ : ∀ t, Contact.A Q j t → Origin Q t ∨ ∃ A B, sc_pair Q A B ∧ A j t := by
    intro t jt
    have ft := local_incidence (frame_direction.mpr
      ((p.1.2.2 fj t).mpr (total_aligned_flip (frame_direction.mp jt))))
    rcases reach t ft with z|⟨_,_,q,h⟩
    · exact .inl z
    exact .inr ⟨_,_,sc_join (rb_shift_back p) q,f,fj,h⟩
  have j' := (spin_agree sym reachJ).mp (raw_transpose sym second)
  have f' := rsl_read sym (rb_shift_back p) fj ((frame_directional sym).mp j')
  exact lift_two_axes eq u v (raw_agree sym loop run (raw_transpose sym first))
    ((frame_directional sym).mpr f')

#print axioms spin_other_quiet
#print axioms spin_other_axis
#print axioms spin_place
#print axioms spin_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
