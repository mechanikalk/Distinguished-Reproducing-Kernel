import RHSpinCorner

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


/-- First-test answers at e are already unique up to their row.
    Only availability of the first test is used. At a common contact d
    take its answer c. Every answer at e lies on f and contacts c. -/
theorem spin_mark_unique (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u)
    (ei : TurnAt Q f e e i) (ej : TurnAt Q f e e j) :
    Contact.Row Q i j := by
  obtain ⟨o,zero,_⟩ := spin_blank sym loop run eq fe
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    (spin_quiet sym).mp fe e (local_incidence (all f)) loop
  have reach := spin_reach sym loop run ff fe eq one
  have first := spin_names sym loop off run zero ff loop
    (fun t et => contact_reach sym loop run (frame_direction.mp et))
    (lift_at_mark eq) (sc_refl Q) (t:=e) rfl
  have proj := spin_project sym loop ff fe reach first one
  obtain ⟨_,d,de,df,_⟩ := (lift_equality.mp eq).1 e
  obtain ⟨c,dc⟩ := one d
  have ce := (spin_mark sym ff loop fe dc).mp df
  have hit {v : X} (ev : TurnAt Q f e e v) : Q v c :=
    (ev.2.2 d c df ce dc.1 Eq Eq (repeat_paired.mpr (sc_refl Q)) v d rfl rfl).mpr de
  have fi := spin_other_axis sym loop run eq fe reach proj ei.1
  have fj := spin_other_axis sym loop run eq fe reach proj ej.1
  obtain ⟨_,_,p,h⟩ := (reach j fj).resolve_left (fun z => z c (hit ej))
  exact ge_touch ((p.1.2.2 h i).mp (total_aligned_flip (frame_direction.mp fi))) (hit ei) (hit ej)

/-- Extend the comparison on the first axis to every input. At a
    contact off the axis, apply the normalized edge test in reverse.
    The image of the test point is fixed by its reading on f. -/
theorem spin_extend (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u)
    (xu : TurnAt Q f e x u) (ej : TurnAt Q f e e j) : Contact.Match Q u j e x := by
  obtain ⟨o,zero,_⟩ := spin_blank sym loop run eq fe
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    (spin_quiet sym).mp fe e (local_incidence (all f)) loop
  have reach := spin_reach sym loop run ff fe eq one
  have first := spin_names sym loop off run zero ff loop
    (fun t et => contact_reach sym loop run (frame_direction.mp et))
    (lift_at_mark eq) (sc_refl Q) (t:=e) rfl
  have proj := spin_project sym loop ff fe reach first one
  rcases spin_visible sym loop run eq ff fe xu with miss|hit
  · exact spin_axis_match sym loop run ff fe eq one reach proj ej xu
      ((spin_axis sym loop run eq fe).mp miss)
  have jj := (spin_corner sym loop run ff fe eq one reach proj ej).1
  have fj := spin_other_axis sym loop run eq fe reach proj ej.1
  obtain ⟨_,_,a,h⟩ := (reach j fj).resolve_left (fun z => z j jj)
  intro H G r i y ui ey
  have p := repeat_paired.mp r
  have axis := frame_direction.mpr (p.1.aligned ey)
  obtain ⟨v,yv⟩ := one y
  have m := spin_axis_match sym loop run ff fe eq one reach proj ej yv axis
  have quiet := spin_response sym loop run ff fe yv ((spin_axis sym loop run eq fe).mpr axis)
  have fv := spin_other_axis sym loop run eq fe reach proj quiet
  obtain ⟨b,vb⟩ := p.2.1.1 v
  obtain ⟨c,ec⟩ := p.2.1.1 e
  have cy := sym _ _ ((p.2.2 ey ec).mp loop)
  have bj := (m _ _ (repeat_paired.mpr (sc_swap sym p)) b c vb ec).mpr cy
  have fb := (p.2.1.2.2 vb f).mp (frame_direction.mp fv)
  have same := ge_touch ((a.1.2.2 h b).mp (total_aligned_flip fb)) bj jj
  have flip : Q u v ↔ Q v u := ⟨sym _ _,sym _ _⟩
  exact (rw_column sym same).symm.trans ((p.2.2 ui vb).symm.trans
    (flip.trans (spin_edge sym ff loop fe yv xu hit).symm))

/-- Every answer passes the comparison at every image of e. -/
theorem spin_joint (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u) :
    ∀ x, ∃ u, TurnAt Q f e x u ∧
      ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x := by
  intro x
  obtain ⟨u,xu⟩ := one x
  exact ⟨u,xu,fun _ ej => spin_extend sym loop run ff fe eq one xu ej⟩

/-- Recover the motion before testing the unit column, using only
    a pointwise existence statement. -/
theorem spin_construct (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u) :
    ∃ R, hs_perp_motion Q R ∧ R f e := by
  obtain ⟨rot,across⟩ := spin_motion sym loop run ff fe eq
    (spin_joint sym loop run ff fe eq one)
  exact ⟨_,rot,across⟩

/-- No global motion, its inverse or its period occurs as an input. -/
theorem spin_forward (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ k, Q k e → ∃ t, Contact.A Q k t ∧ Q k t) ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧ sx_quiet Q f e ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∀ x, ∃ u, TurnAt Q f e x u) : DirectionTests Q e := by
  obtain ⟨sym,loop,col,roots,f,ff,fe,eq,one⟩ := h
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    (spin_quiet sym).mp fe e (local_incidence (all f)) loop
  have run := (lift_square sym loop off).mpr roots
  exact spin_recover ⟨sym,loop,col,roots,f,ff,fe,eq,spin_joint sym loop run ff fe eq one⟩

#print axioms spin_mark_unique
#print axioms spin_extend
#print axioms spin_joint
#print axioms spin_construct
#print axioms spin_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
