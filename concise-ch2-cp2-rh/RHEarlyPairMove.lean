import RHEarlyConjRead
import RHEarlyTimes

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


/-- Moving the first slot by H moves its reading by the inverse
    partner. Use commutativity to pass H through each test. -/
theorem early_pair_first (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (comm : hs_pair_order Q)
    (h : sc_pair Q H G) (xu : H x u) (ba : G b a) (r : RawRead Q e x y a) :
    RawRead Q e u y b := by
  have eb := (h.2.1.2.2 ba e).mpr (frame_direction.mp r.1)
  apply raw_of_match sym loop run (frame_direction.mpr eb)
  intro A B p i j ui ej
  obtain ⟨k,ek⟩ := h.1.1 e
  obtain ⟨v,kv⟩ := p.1.1 k
  obtain ⟨l,jl⟩ := h.1.1 j
  have q := repeat_paired.mp p
  have vl := comm h q ek kv ej jl
  have read := r.2.1 _ _ (repeat_paired.mpr (sc_join h q)) i v ⟨u,xu,ui⟩ ⟨k,ek,kv⟩
  exact read.trans ((vl a).trans (h.2.2 jl ba).symm)

/-- Turning both arguments transposes the cell. The same test
    moves across the perpendicular motion by pencil balance. -/
theorem early_pair_turn (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (xu : R x u) (yv : R y v) : Contact.Match Q u v y x := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ L J, pmv_pair Q L J ∧ L e a :=
    fun h => hs_closure_axes zero sym (repeat_closure sym loop run) h
  intro H G p i j ui yj
  obtain ⟨l,jl⟩ := rot.1.left j
  have test := hs_pencil_balance sym rot fe zero slide oe axes off (repeat_paired.mp p) ui yj yv jl
  exact test.trans ((rot.1.edge xu jl).symm.trans ⟨sym _ _,sym _ _⟩)

/-- A point can be moved to a contact of e by a paired change,
    or it misses the entire reference direction. -/
theorem early_pair_split (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) (x : X) :
    Same Q e x o ∨ ∃ H G u, sc_pair Q H G ∧ H x u ∧ Q u e := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  rcases hs_axis_split sym rot fe zero
    (hs_closure_axes zero sym (repeat_closure sym loop run)) off cover x with ⟨k,ek,xk⟩|quiet
  · obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (rw_align ek)).resolve_left
      (fun z => z x (sym _ _ xk))
    obtain ⟨u,ux⟩ := p.2.1.2.1 x
    exact .inr ⟨_,_,u,rb_shift_back (sc_swap sym p),ux,((sc_swap sym p).2.2 ux h).mpr xk⟩
  exact .inl (fun t et => ⟨fun q => (quiet t et q).elim,fun q => (zero t q).elim⟩)

#print axioms early_pair_first
#print axioms early_pair_turn
#print axioms early_pair_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
