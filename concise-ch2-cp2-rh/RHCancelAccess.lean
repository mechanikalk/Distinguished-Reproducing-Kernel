import RHStepReturn
import RHStepPoint

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Only a blank answer on the f direction needs to be reflected.
    If all tests were on e, there could be no perpendicular pair,
    so even f could return the blank. -/
theorem cancel_start (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (one : ∀ x, ∃ u, TestAt Q f e x u)
    (back : ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x) :
    Contact.Reproduce Q e ∧ ∃ o, Origin Q o := by
  obtain ⟨j,ej⟩ := one e
  have quiet := (spin_quiet sym).mp ej.1
  have off : ¬ ∀ t, Contact.A Q e t := by
    intro all
    have z : Origin Q j := fun t => quiet t (all t)
    have fj : TestAt Q f e f j := by
      refine ⟨fun t _ => z t,?_⟩
      intro p q _ qe pq
      exact ((spin_quiet sym).mp pq e
        (frame_direction.mpr (total_aligned_flip (frame_direction.mp (all p)))) qe).elim
    exact back f j (.inl (fun _ => Iff.rfl)) fj z f ff
  have run := (lift_square sym loop off).mpr roots
  obtain ⟨o,eo,jo⟩ := step_project total j
  refine ⟨run,o,?_⟩
  rcases contact_reach sym loop run (frame_direction.mp eo) with z|⟨_,_,p,h⟩
  · exact z
  obtain ⟨v,ev⟩ := p.2.1.1 e
  have a := frame_direction.mpr (p.2.1.aligned ev)
  exact (quiet v a ((jo v a).mpr ((p.2.2 h ev).mp loop))).elim

/-- A test along f that cannot be reached would give a blank answer. -/
theorem cancel_access (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (back : ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x) :
    ∀ t, Contact.A Q f t → ¬ Origin Q t → ¬ ¬ ∃ H G, sc_pair Q H G ∧ H f t := by
  intro t ft live miss
  apply live
  refine back t o ft ?_ zero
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

/-- The same restricted test suffices for the implication on silent inputs. -/
theorem cancel_turn (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (fe : sx_quiet Q f e) (zero : Origin Q o)
    (back : ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x)
    (xu : TestAt Q f e x u) : TurnAt Q f e x u := by
  refine ⟨xu.1,?_,xu.2⟩
  intro quiet
  have miss := blank_unseen sym loop ff fe xu quiet
  intro t ft xt
  have a := frame_direction.mpr (rw_align ft)
  exact back t o a (blank_hidden sym zero miss a xt) zero x (sym _ _ xt)

#print axioms cancel_start
#print axioms cancel_access
#print axioms cancel_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
