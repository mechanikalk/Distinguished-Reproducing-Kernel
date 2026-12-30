import RHSpinPlace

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


/-- Compute the two naming operations from the first mark and the
    single further mark supplied by evaluating e. -/
theorem spin_basis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (total : ∀ x, ∃ u, TurnAt Q f e x u ∧
      ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x) :
    (∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t) ∧
    (∀ u, ∃ a, Contact.A Q f a ∧ Contact.Match Q u e f a) ∧
    ∃ j H G, TurnAt Q f e e j ∧ Q j j ∧ sc_pair Q H G ∧ H f j ∧
      (∀ u, ∃ a, Contact.A Q e a ∧ Contact.Match Q u j e a) := by
  obtain ⟨o,zero,_⟩ := spin_blank sym loop run eq fe
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    (spin_quiet sym).mp fe e (local_incidence (all f)) loop
  have one : ∀ x, ∃ u, TurnAt Q f e x u := fun x =>
    (total x).imp (fun _ h => h.1)
  have reach := spin_reach sym loop run ff fe eq one
  have first := spin_names sym loop off run zero ff loop
    (fun t et => contact_reach sym loop run (frame_direction.mp et))
    (lift_at_mark eq) (sc_refl Q) (t:=e) rfl
  have proj := spin_project sym loop ff fe reach first one
  obtain ⟨j,ej,jj,_⟩ := spin_next loop total
  have f' := spin_other_axis sym loop run eq fe reach proj ej.1
  obtain ⟨_,_,p,fj⟩ := (reach j f').resolve_left (fun z => z j jj)
  exact ⟨reach,first,j,_,_,ej,jj,p,fj,spin_names sym loop off run zero loop ff reach proj p fj⟩

/-- A comparison test respects replacement by the same row. -/
theorem spin_change (uv : Contact.Row Q u v) (m : Contact.Match Q u a b x) :
    Contact.Match Q v a b x := by
  intro A B p i j vi bj
  obtain ⟨w,uw⟩ := p.1.1 u
  have wi := rw_pair_congr (repeat_paired.mp p) uw vi uv
  exact (wi a).symm.trans (m A B p w j uw bj)

/-- Names of the same output row are interchangeable at the tests. -/
theorem spin_rename (xu : TurnAt Q s t x u) (uv : Contact.Row Q u v) :
    TurnAt Q s t x v := by
  exact ⟨fun i xi vi => xu.1 i xi ((uv i).mpr vi),
    fun tv => xu.2.1 (fun i ti ui => tv i ti ((uv i).mp ui)),
    fun p q ps qt pq => spin_change uv (xu.2.2 p q ps qt pq)⟩

/-- Construct a predecessor of any requested row. Name its two
    readings, place the corresponding input, then use first and
    second comparisons to identify the output. -/
theorem spin_onto (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (total : ∀ x, ∃ u, TurnAt Q f e x u ∧
      ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x) :
    ∀ u, ∃ x, TurnAt Q f e x u ∧ ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x := by
  obtain ⟨reach,first,j,_,_,ej,_,p,fj,second⟩ := spin_basis sym loop run ff fe eq total
  intro u
  obtain ⟨b,fb,ub⟩ := first u
  obtain ⟨a,ea,ua⟩ := second u
  obtain ⟨x,xa,xb⟩ := spin_place sym loop run eq fe reach ea fb
  obtain ⟨v,xv,all⟩ := total x
  have m := (spin_agree sym reach).mpr xb
  have n := (spin_agree sym (fun t et => contact_reach sym loop run (frame_direction.mp et))).mpr xa
  have vu := spin_unique sym loop run eq reach p fj
    (raw_chain (spin_reference ff loop fe xv) (raw_chain m (raw_flip ub)))
    (raw_chain (all j ej) (raw_chain n (raw_flip ua)))
  exact ⟨x,spin_rename xv vu,fun k ek => spin_change vu (all k ek)⟩

/-- The pointwise answers force a unique output row. -/
theorem spin_determined (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (total : ∀ x, ∃ u, TurnAt Q f e x u ∧
      ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x)
    (xu : TurnAt Q f e x u ∧ ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x)
    (xv : TurnAt Q f e x v ∧ ∀ j, TurnAt Q f e e j → Contact.Match Q v j e x) :
    Contact.Row Q u v := by
  obtain ⟨reach,_,j,_,_,ej,_,p,fj,_⟩ := spin_basis sym loop run ff fe eq total
  exact spin_unique sym loop run eq reach p fj
    (raw_chain (spin_reference ff loop fe xu.1) (raw_flip (spin_reference ff loop fe xv.1)))
    (raw_chain (xu.2 j ej) (raw_flip (xv.2 j ej)))

#print axioms spin_basis
#print axioms spin_change
#print axioms spin_rename
#print axioms spin_onto
#print axioms spin_determined
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
