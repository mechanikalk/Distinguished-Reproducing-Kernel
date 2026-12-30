import RHRepeatReverse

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


/-- Return alone supplies a contact common to a and a second image
    of e. This proof needs just one implication at one paired test. -/
theorem repeat_cell (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (pair : sc_pair Q H G) (eu : H e u) (ve : G v e)
    (read : Contact.Match Q e a v u) (ub : H u b) : ∃ t, Q a t ∧ Q b t := by
  obtain ⟨z,ez⟩ := pair.2.1.1 e
  obtain ⟨t,zt⟩ := pair.2.1.1 z
  have g := sc_swap sym pair
  have test := read _ _ (repeat_paired.mpr (sc_join g g)) t z ⟨z,ez,zt⟩ ⟨e,ve,ez⟩
  have uz := (pair.2.2 eu ez).mp loop
  exact ⟨t,sym _ _ (test.mpr (sym _ _ uz)),(pair.2.2 ub zt).mp uz⟩

/-- The common contact forces agreement on the entire row.
    Repeated motion and even its endpoint are conclusions. -/
theorem repeat_twice (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (ea : Aligned Q e a) (pair : sc_pair Q H G) (eu : H e u) (ve : G v e)
    (read : Contact.Match Q e a v u) (ub : H u b) : SameRow Q b a := by
  obtain ⟨t,at',bt⟩ := repeat_cell sym loop pair eu ve read ub
  have ae := total_aligned_flip ea
  have ab := (pair.1.2.2 ub a).mp ((pair.1.2.2 eu a).mp ae)
  exact ge_touch (total_aligned_flip ab) bt at'

/-- No frame, arithmetic, root, prescribed origin or decidability. -/
theorem repeat_witness (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) :
    ∀ a, Aligned Q e a → Origin Q a ∨
      ∃ H G u v, sc_pair Q H G ∧ H e u ∧ G v e ∧ H u a ∧ Contact.Match Q e a v u := by
  intro a ea
  rcases run a (frame_direction.mpr ea) with zero|⟨x,y,u,v,au,av,xy,yx,read,hit⟩
  · exact .inl zero
  obtain ⟨H,G,pair,eu,ve⟩ := repeat_legs sym loop au av xy yx hit
  obtain ⟨b,ub⟩ := pair.1.1 u
  have row := repeat_twice sym loop ea pair eu ve read ub
  obtain ⟨U,q,sat⟩ := ge_saturate pair
  exact .inr ⟨U,G,u,v,q,sat _ _ _ eu am_refl,ve,sat _ _ _ ub row,read⟩

theorem repeat_roots (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) :
    ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H G u, sc_pair Q H G ∧ H e u ∧ H u a := by
  intro a ea
  rcases repeat_witness sym loop run a ea with z|⟨H,G,u,_,p,eu,_,ua,_⟩
  · exact .inl z
  exact .inr ⟨H,G,u,p,eu,ua⟩

theorem repeat_closure (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) : hs_axis_closure Q e :=
  hs_roots_close sym (repeat_roots sym loop run)

#print axioms repeat_cell
#print axioms repeat_twice
#print axioms repeat_witness
#print axioms repeat_roots
#print axioms repeat_closure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
