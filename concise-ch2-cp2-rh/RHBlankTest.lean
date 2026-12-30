import RHSpinPoint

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


/-- Compare a perpendicular answer with every perpendicular pair
    at the two unit contacts. There is no clause for reflection of
    a silent reading. -/
def TestAt (Q : X → X → Prop) (f e x u : X) :=
  sx_quiet Q x u ∧
    ∀ p q, Q p f → Q q e → sx_quiet Q p q → Contact.Match Q u q p x

theorem blank_forget (xu : TurnAt Q f e x u) : TestAt Q f e x u :=
  ⟨xu.1,xu.2.2⟩

theorem blank_total (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    ∀ x, ∃ u, TestAt Q f e x u := by
  intro x
  obtain ⟨u,xu,_⟩ := (share x x (.inl rfl)).mp (fun _ _ => Iff.rfl)
  exact ⟨u,xu⟩

/-- At the blank, (5) is comparison of the whole row. -/
theorem blank_read (zero : Origin Q o) :
    Contact.Agree Q o x o ↔ Origin Q x := by
  refine ⟨fun same t xt => zero t ((same t (.inr ?_)).mp xt),?_⟩
  · exact fun ⟨a,oa,_⟩ => zero a oa
  exact fun z t _ => ⟨fun q => (z t q).elim,fun q => (zero t q).elim⟩

theorem blank_self (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) :
    TestAt Q f e o o := by
  refine ⟨fun t _ => zero t,?_⟩
  intro p q _ _ _ H G h b i ob _
  have z := (sc_origin (repeat_paired.mp h) ob).mp zero
  exact ⟨fun hit => (z q hit).elim,fun hit => (zero i (sym _ _ hit)).elim⟩

/-- Only the converse of sharing at the blank is needed here. -/
theorem blank_reflect (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (back : ∀ x, (∃ u, TestAt Q f e x u ∧ TestAt Q f e o u) → Contact.Agree Q o x o) :
    ∀ t, TestAt Q f e t o → Origin Q t :=
  fun x xo => (blank_read zero).mp (back x ⟨o,xo,blank_self sym zero⟩)

/-- If x is silent at every paired image of f, then each test t
    in the f direction that contacts x would admit the blank.
    At a hypothetical contact the paired image of f must equal t
    as a row, making that image visible at x. -/
theorem blank_hidden (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (miss : ∀ H G a, Contact.Paired Q H G → H f a → ¬ Q a x)
    (ft : Contact.A Q f t) (xt : Q x t) : TestAt Q f e t o := by
  refine ⟨fun z _ => zero z,?_⟩
  intro p q pf _ _ H G r b i ob pi
  have z := (sc_origin (repeat_paired.mp r) ob).mp zero
  refine ⟨fun hit => (z q hit).elim,?_⟩
  intro it
  apply False.elim
  obtain ⟨g,fg⟩ := r.2.1.1 f
  have ig := (r.2.2 pi fg).mp pf
  have tg := (r.2.1.2.2 fg t).mp (local_incidence ft)
  have row := ge_touch (frame_direction.mp tg) (sym _ _ it) (sym _ _ ig)
  exact miss G H g (repeat_paired.mpr (sc_swap sym (repeat_paired.mp r))) fg
    ((row x).mp (sym _ _ xt))

/-- Silence on e excludes a contact after every change of f. -/
theorem blank_unseen (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (fe : sx_quiet Q f e)
    (xu : TestAt Q f e x u) (quiet : sx_quiet Q e u) :
    ∀ H G a, Contact.Paired Q H G → H f a → ¬ Q a x := by
  intro H G a r fa ax
  obtain ⟨v,uv⟩ := r.1.1 u
  obtain ⟨b,be⟩ := r.2.1.2.1 e
  have ve := (xu.2 f e ff loop fe H G r v a uv fa).mpr ax
  exact (spin_quiet sym).mp quiet b ((r.2.1.2.2 be e).mpr (.inl (fun _ => Iff.rfl)))
    ((r.2.2 uv be).mpr ve)

/-- Reflection of a silent reading follows from the test at the
    blank. No whole-table geometry, steps or motion is needed. -/
theorem blank_silent (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (fe : sx_quiet Q f e) (zero : Origin Q o)
    (back : ∀ t, TestAt Q f e t o → Origin Q t)
    (xu : TestAt Q f e x u) (quiet : sx_quiet Q e u) : sx_quiet Q f x := by
  have miss := blank_unseen sym loop ff fe xu quiet
  intro t ft xt
  exact back t (blank_hidden sym zero miss (frame_direction.mpr (rw_align ft)) xt)
    x (sym _ _ xt)

/-- At fixed marks the two predicates coincide on every pair. -/
theorem blank_test (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (fe : sx_quiet Q f e) (zero : Origin Q o)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) (x u : X) :
    TestAt Q f e x u ↔ TurnAt Q f e x u := by
  have back := blank_reflect sym zero (fun t h => (share o t (.inr zero)).mpr h)
  exact ⟨fun xu => ⟨xu.1,blank_silent sym loop ff fe zero back xu,xu.2⟩,blank_forget⟩

#print axioms TestAt
#print axioms blank_forget
#print axioms blank_total
#print axioms blank_read
#print axioms blank_self
#print axioms blank_reflect
#print axioms blank_hidden
#print axioms blank_unseen
#print axioms blank_silent
#print axioms blank_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
