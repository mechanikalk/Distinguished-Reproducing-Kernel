import RHBlankTest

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


/-- A point sharing a blank output with a blank has no contacts. -/
theorem blank_output (sym : ∀ x y, Q x y → Q y x) (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u))
    (xu : TestAt Q f e x u) (z : Origin Q u) : Origin Q x :=
  blank_reflect sym z (fun t h => (share u t (.inr z)).mpr h) x xu

/-- The answer at e cannot be blank. Its silence in the direction of
    e supplies a point outside that direction and a blank projection. -/
theorem blank_start (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    Contact.Reproduce Q e ∧ ∃ o, Origin Q o := by
  obtain ⟨j,ej⟩ := blank_total share e
  have quiet := (spin_quiet sym).mp ej.1
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => blank_output sym share ej (fun t => quiet t (all t)) e loop
  have run := (lift_square sym loop off).mpr roots
  obtain ⟨o,eo,jo⟩ := lift_at_mark eq j
  refine ⟨run,o,?_⟩
  rcases contact_reach sym loop run (frame_direction.mp eo) with z|⟨_,_,p,h⟩
  · exact z
  obtain ⟨v,ev⟩ := p.2.1.1 e
  have a := frame_direction.mpr (p.2.1.aligned ev)
  exact (quiet v a ((jo v a).mpr ((p.2.2 h ev).mp loop))).elim

/-- A live point of the second direction cannot be excluded
    from all paired changes of its mark. This is double negation. -/
theorem blank_access (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (back : ∀ t, TestAt Q f e t o → Origin Q t) : ∀ t, Contact.A Q f t → ¬ Origin Q t → ¬ ¬ ∃ H G, sc_pair Q H G ∧ H f t := by
  intro t ft live miss
  apply live
  apply back
  refine ⟨fun b _ => zero b,?_⟩
  intro p q pf _ _ H G h a i oa pi
  have pair := repeat_paired.mp h
  have z := (sc_origin pair oa).mp zero
  refine ⟨fun aq => (z q aq).elim,?_⟩
  intro it
  obtain ⟨b,bt⟩ := pair.2.1.2.1 t
  have bf := (pair.2.1.2.2 bt f).mpr (frame_direction.mp ft)
  have bp := sym _ _ ((pair.2.2 pi bt).mpr it)
  have fb := ge_touch bf (sym _ _ pf) bp
  obtain ⟨g,fg⟩ := pair.2.1.1 f
  obtain ⟨_,s,sat⟩ := ge_saturate (sc_swap sym pair)
  exact (miss ⟨_,_,s,sat _ _ _ fg (rw_pair_congr (sc_swap sym pair) fg bt fb)⟩).elim

/-- Equal readings on two marks determine a row. In particular
    a point silent in both is blank. -/
theorem blank_both (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x := by
  have row := both x o
    (fun t et => ⟨fun h => ((spin_quiet sym).mp ex t et h).elim,fun h => (zero t h).elim⟩)
    (fun t ft => ⟨fun h => ((spin_quiet sym).mp fx t ft h).elim,fun h => (zero t h).elim⟩)
  exact fun t h => zero t ((row t).mp h)

/-- The two marks do not contact each other. Otherwise both are
    corners and their common row makes the answer at e blank. -/
theorem blank_apart (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (zero : Origin Q o) (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) : ¬ Q f e := by
  intro h
  have row := local_corner sym both h ff loop (sym _ _ h)
  obtain ⟨j,ej⟩ := blank_total share e
  have fj : sx_quiet Q f j := by
    intro t ft
    have et := frame_direction.mpr (total_aligned_flip
      (am_along (total_aligned_flip (rw_align ft)) row))
    exact (spin_quiet sym).mp ej.1 t et
  exact blank_output sym share ej (blank_both sym zero both ej.1 fj) e loop

/-- Any two normalized inputs with a common perpendicular output
    have the same row, by testing at every x. -/
theorem blank_unique (one : ∀ x, ∃ u, TestAt Q f e x u)
    (pf : Q p f) (df : Q d f) (we : Q r e)
    (pw : sx_quiet Q p r) (dw : sx_quiet Q d r) : Contact.Row Q p d := by
  intro x
  obtain ⟨u,xu⟩ := one x
  have id := repeat_paired.mpr (sc_refl Q)
  exact (xu.2 p r pf we pw Eq Eq id u p rfl rfl).symm.trans
    (xu.2 d r df we dw Eq Eq id u d rfl rfl)

#print axioms blank_output
#print axioms blank_start
#print axioms blank_access
#print axioms blank_both
#print axioms blank_apart
#print axioms blank_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
