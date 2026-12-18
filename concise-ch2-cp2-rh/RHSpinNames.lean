import RHSpinEdge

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


/-- With access to every nonblank test on an axis, matching all
    changes of name is precisely directional agreement. -/
theorem spin_agree (sym : ∀ x y, Q x y → Q y x)
    (reach : ∀ t, Contact.A Q k t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H k t) :
    Contact.Match Q k x k y ↔ Contact.Agree Q k x y := by
  constructor
  · intro m t kt
    rcases reach t kt with z|⟨_,_,p,h⟩
    · exact ⟨fun q => (z x (sym _ _ q)).elim,fun q => (z y (sym _ _ q)).elim⟩
    have eq := m _ _ (repeat_paired.mpr p) t t h h
    exact ⟨fun q => sym _ _ (eq.mp (sym _ _ q)),fun q => sym _ _ (eq.mpr (sym _ _ q))⟩
  intro eq H G p i j ki kj
  have a := (p.1.2.2 ki k).mp (.inl (fun _ => Iff.rfl))
  have row := sc_row (repeat_paired.mp p) ki kj y
  exact Iff.trans ⟨fun ix => sym _ _ ((eq i a).mp (sym _ _ ix)),
    fun iy => sym _ _ ((eq i a).mpr (sym _ _ iy))⟩ row

/-- Read u against t and name the result on the axis of s.
    Pull a successful comparison and a unit comparison back through
    the same change. A silent reading is named by a blank. -/
theorem spin_name (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ t, Contact.A Q e t) (run : Contact.Reproduce Q e)
    (zero : Origin Q o) (ss : Q s s)
    (read : sx_quiet Q t u ∨ ∃ H G i, sc_pair Q H G ∧ H t i ∧ Q u i) :
    ∃ a, Contact.A Q s a ∧ Contact.Match Q u t s a := by
  rcases read with silent|⟨_,_,i,p,ti,ui⟩
  · refine ⟨o,.inr (fun ⟨b,_,ob⟩ => zero b ob),raw_transpose sym ?_⟩
    intro A B q i j ti oj
    have z := (sc_origin (repeat_paired.mp q) oj).mp zero
    exact ⟨fun iu => ((spin_quiet sym).mp silent i
      ((q.1.2.2 ti t).mp (.inl (fun _ => Iff.rfl))) (sym _ _ iu)).elim,fun h => (z s h).elim⟩
  obtain ⟨a,as'⟩ := p.1.2.1 s
  have m := raw_chain ((lift_contact sym loop off run).mp ui)
    (raw_flip ((lift_contact sym loop off run).mp ss))
  exact ⟨a,frame_direction.mpr ((p.1.2.2 as' s).mpr am_unit),
    raw_second m (sc_swap sym p) ti as'⟩

/-- Naming still works with t any live name reached from k. -/
theorem spin_names (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ t, Contact.A Q e t) (run : Contact.Reproduce Q e)
    (zero : Origin Q o) (ss : Q s s) (kk : Q k k)
    (reach : ∀ t, Contact.A Q k t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H k t)
    (project : ∀ x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a)
    (p : sc_pair Q H G) (kt : H k t) :
    ∀ u, ∃ a, Contact.A Q s a ∧ Contact.Match Q u t s a := by
  intro u
  apply spin_name sym loop off run zero ss
  rcases lift_split kk reach project u with miss|⟨i,ki,ui⟩
  · exact .inl ((spin_quiet sym).mpr fun b tb =>
      (spin_quiet sym).mp miss b (local_incidence (frame_direction.mpr
        ((p.1.2.2 kt b).mpr (total_aligned_flip (frame_direction.mp tb))))))
  obtain ⟨_,_,q,h⟩ := (reach i ki).resolve_left (fun z => z u (sym _ _ ui))
  exact .inr ⟨_,_,i,sc_join (rb_shift_back p) q,⟨k,kt,h⟩,ui⟩

/-- The first mark comparison gives a projection onto the second
    direction, without pulling through a pre-existing motion. -/
theorem spin_project (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (fe : sx_quiet Q f e)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (names : ∀ u, ∃ a, Contact.A Q f a ∧ Contact.Match Q u e f a)
    (one : ∀ x, ∃ u, TurnAt Q f e x u) :
    ∀ x, ∃ b, Contact.A Q f b ∧ Contact.Agree Q f x b := by
  intro x
  obtain ⟨u,xu⟩ := one x
  obtain ⟨a,fa,m⟩ := names u
  exact ⟨a,fa,(spin_agree sym reach).mp (raw_chain (raw_flip (spin_reference ff loop fe xu)) m)⟩

#print axioms spin_agree
#print axioms spin_name
#print axioms spin_names
#print axioms spin_project
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
