import RHFrameDirection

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

variable {K L : X → X → X → Prop}

/-- Reversing the contact polarity leaves every directional comparison
    unchanged. The unit still distinguishes the two contact relations. -/
theorem calibration_faces (s : rax_solution Q e K L) :
    (∀ k x, Contact.A (Links K) k x ↔ Contact.A (Links L) k x) ∧
    (∀ k x y, Contact.Agree (Links K) k x y ↔ Contact.Agree (Links L) k x y) ∧
    ¬ Links K e e ∧ Links L e e := by
  have t := (hs_both_inputs s).1
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp t)
  obtain ⟨off,onL⟩ := hs_face_order s
  have links : Equivalent (po_flip (Links K) o) (Links L) := by
    rcases au_pair w k l with h|h
    · exact h.2
    exact (off ((h.1 e e).mpr onL)).elim
  have neg := (an_map w).1
  refine ⟨?_,?_,off,onL⟩
  · intro i x
    calc
      Contact.A (Links K) i x ↔ Aligned (Links K) i x := frame_direction
      _ ↔ Aligned (po_flip (Links K) o) i x := (mi_align w.1 neg).symm
      _ ↔ Aligned (Links L) i x := aligned_change links i x
      _ ↔ Contact.A (Links L) i x := frame_direction.symm
  intro i x y
  calc
    Contact.Agree (Links K) i x y ↔ Same (Links K) i x y := frame_directional w.1
    _ ↔ Same (po_flip (Links K) o) i x y := (mi_parallel w.1 neg).symm
    _ ↔ Same (Links L) i x y := links.same i x y
    _ ↔ Contact.Agree (Links L) i x y := (frame_directional (fun _ _ => links_swap)).symm

/-- Reading the input through the compact table gives its original
    directions and agreements, whichever face supplied the contacts. -/
theorem calibration_inputs (s : rax_solution Q e K L) :
    (∀ k x, Contact.A Q k x ↔ Contact.A (Links K) k x) ∧
    (∀ k x y, Contact.Agree Q k x y ↔ Contact.Agree (Links K) k x y) := by
  have read {U : X → X → X → Prop} (d : Equivalent Q (Links U)) :
      (∀ k x, Contact.A Q k x ↔ Contact.A (Links U) k x) ∧
      (∀ k x y, Contact.Agree Q k x y ↔ Contact.Agree (Links U) k x y) := by
    have sym : ∀ a b, Q a b → Q b a :=
      fun a b h => (d b a).mpr (links_swap ((d a b).mp h))
    exact ⟨fun k x => frame_direction.trans ((aligned_change d k x).trans frame_direction.symm),
      fun k x y => (frame_directional sym).trans
        ((d.same k x y).trans (frame_directional (fun _ _ => links_swap)).symm)⟩
  rcases (hs_input_faces s).mp s with d|d
  · exact read d
  obtain ⟨a,b⟩ := read d
  obtain ⟨axis,agree,_⟩ := calibration_faces s
  exact ⟨fun k x => (a k x).trans (axis k x).symm,
    fun k x y => (b k x y).trans (agree k x y).symm⟩

#print axioms calibration_faces
#print axioms calibration_inputs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
