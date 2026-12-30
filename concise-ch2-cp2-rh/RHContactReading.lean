import RHContactRadial
import RHContactCell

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

/-- Read a comparison step at any image of its fixed argument.
    A hit on either side certifies that the fixed row is live. -/
theorem contact_move_image (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (move : CalMove (Contact.Agree Q) o k x y)
    (pair : sc_pair Q H G) (kt : H k t) : Q x t ↔ Q y t := by
  have test (live : ¬ Origin Q t) : Q x t ↔ Q y t := by
    have ne : ¬ CalRow (Contact.Agree Q) k o := by
      intro row
      apply live
      exact (sc_origin pair kt).mp (fun j h => zero j ((calibration_row.mp row j).mp h))
    exact move ne t (frame_direction.mpr ((pair.1.2.2 kt k).mp am_unit))
  exact ⟨fun h => (test (fun z => z x (sym _ _ h))).mp h,
    fun h => (test (fun z => z y (sym _ _ h))).mpr h⟩

/-- To change the other argument, pull the fixed one back through the
    second motion and read the original step at that preimage. -/
theorem contact_move_pair (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (move : CalMove (Contact.Agree Q) o k x y)
    (pair : sc_pair Q H G) (xu : H x u) (yv : H y v) : Q k u ↔ Q k v := by
  obtain ⟨j,jk⟩ := pair.2.1.2.1 k
  have read := contact_move_image sym zero move (rb_shift_back (sc_swap sym pair)) jk
  have test : Q u k ↔ Q v k := (pair.2.2 xu jk).symm.trans (read.trans (pair.2.2 yv jk))
  exact ⟨fun h => sym _ _ (test.mp (sym _ _ h)),fun h => sym _ _ (test.mpr (sym _ _ h))⟩

/-- A reading of the unit column agrees with its input in the
    unit direction. Each live test uses one and the same paired
    motion throughout the five changes of argument. -/
theorem contact_read (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (run : Contact.Reproduce Q e) (row : SameRow Q i e)
    (value : CalValue (CalAxis (Contact.Agree Q)) (Contact.Agree Q) i o x e a) :
    Contact.Agree Q e x a := by
  obtain ⟨_,q,t,p,aq,it,qp,te,px⟩ := value
  intro u eu
  rcases contact_reach sym loop run (frame_direction.mp eu) with z|⟨H,G,pair,hu⟩
  · exact ⟨fun h => (z x (sym _ _ h)).elim,fun h => (z a (sym _ _ h)).elim⟩
  obtain ⟨j,ij⟩ := pair.1.1 i
  obtain ⟨v,tv⟩ := pair.1.1 t
  have ju := rw_pair_congr pair ij hu row
  have first : Q a u ↔ Q a j := (rw_column sym ju).symm
  have left := (contact_move_image sym zero aq pair ij).trans
    (contact_move_pair sym zero it pair ij tv)
  have mid := contact_move_image sym zero qp pair tv
  have right := (contact_move_pair sym zero te pair tv hu).trans
    (contact_move_image sym zero px pair hu)
  exact (first.trans (left.trans (mid.trans right))).symm

#print axioms contact_move_image
#print axioms contact_move_pair
#print axioms contact_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
