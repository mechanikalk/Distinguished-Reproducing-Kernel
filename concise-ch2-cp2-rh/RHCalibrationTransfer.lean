import RHCalibrationTables
import RHCalibrationDirection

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
variable {R : X → X → Prop} {E F U V : X → X → X → Prop}



/-- The comparison predicate may be given in a different presentation.
    Substitution is pointwise throughout. -/
theorem calibration_full_of (read : ∀ k x y, E k x y ↔ F k x y) :
    CalFull E x ↔ CalFull F x :=
  ⟨fun p u v h k => (read _ _ _).mp (p u v ((read _ _ _).mpr h) k),
   fun p u v h k => (read _ _ _).mpr (p u v ((read _ _ _).mp h) k)⟩

theorem calibration_axis_of (w : rw_marked Q e o f M D P)
    (read : ∀ k x y, E k x y ↔ Contact.Agree Q k x y) :
    CalAxis E k x ↔ Contact.A Q k x := by
  apply Iff.trans _ (calibration_axis w)
  exact or_congr (calibration_full_of read)
    ⟨fun p u v h => (read _ _ _).mp (p u v ((read _ _ _).mpr h)),
     fun p u v h => (read _ _ _).mpr (p u v ((read _ _ _).mp h))⟩

theorem calibration_move_of (read : ∀ k x y, E k x y ↔ F k x y) :
    CalMove E o k x y ↔ CalMove F o k x y :=
  ⟨fun h n => (read _ _ _).mp (h (fun r => n (fun i => (read _ _ _).mp (r i)))),
   fun h n => (read _ _ _).mpr (h (fun r => n (fun i => (read _ _ _).mpr (r i))))⟩

/-- Reconstruct addition, multiplication and the pairing from the
    same ternary relation. Neither of the two contact tables is an
    argument of the three constructions on the left. -/
theorem calibration_terms (w : rw_marked Q e o f M D P)
    (read : ∀ k x y, E k x y ↔ Contact.Agree Q k x y) :
    (∀ x y z, CalAdd (CalAxis E) E x y z ↔ IntrinsicSum Q x y z) ∧
    (∀ a x y, CalMul (CalAxis E) E e o a x y ↔ am_mul Q e o a x y) ∧
    (∀ x y a, CalValue (CalAxis E) E e o x y a ↔ ap_value Q e o x y a) := by
  have blank (i : X) : CalBlank (CalAxis E) i ↔ Origin Q i :=
    (show (∀ t, CalAxis E i t) ↔ ∀ t, Contact.A Q i t from
      ⟨fun h t => (calibration_axis_of w read).mp (h t),
       fun h t => (calibration_axis_of w read).mpr (h t)⟩).trans (calibration_blank w)
  have same := fun i u v => (read i u v).trans (frame_directional w.1)
  refine ⟨fun _ _ _ => calibration_add_of blank same,
    fun _ _ _ => calibration_mul_of w blank same,?_⟩
  intro x y a
  apply Iff.trans _ (calibration_value w)
  exact and_congr (calibration_axis_of w read) (exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr (calibration_move_of read)
      (and_congr (calibration_move_of read) (and_congr (calibration_move_of read)
        (and_congr (calibration_move_of read) (calibration_move_of read)))))

theorem calibration_tables_of (w : rw_marked Q e o f M D P)
    (read : ∀ k x y, E k x y ↔ Contact.Agree Q k x y) :
    (∀ x y z, CalCompact (CalAxis E) E e o x y z ↔ ac_compact Q e o x y z) ∧
    (∀ x y z, CalPartner (CalAxis E) E e o x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨add,mul,value⟩ := calibration_terms w read
  have plus (x y z : X) := (add x y z).trans (calibration_add w).symm
  have times (x y z : X) := (mul x y z).trans (calibration_mul w).symm
  have pair (x y z : X) := (value x y z).trans (calibration_value w).symm
  have shift (a z : X) :
      CalShift (CalAxis E) E e o a z ↔ CalShift (Contact.A Q) (Contact.Agree Q) e o a z :=
    exists_congr fun _ => exists_congr fun _ =>
      and_congr (plus _ _ _) (and_congr (times _ _ _) (times _ _ _))
  have row (x y : X) : CalRow E x y ↔ CalRow (Contact.Agree Q) x y :=
    ⟨fun p i => (read _ _ _).mp (p i),fun p i => (read _ _ _).mpr (p i)⟩
  constructor
  · intro x y z
    apply Iff.trans _ (calibration_compact w)
    exact exists_congr fun _ => and_congr (pair _ _ _) (shift _ _)
  intro x y z
  apply Iff.trans _ (calibration_partner w)
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (pair _ _ _) (and_congr (plus _ _ _)
      (and_congr (shift _ _) (or_congr (and_congr (row _ _) (row _ _)) (times _ _ _))))

#print axioms calibration_full_of
#print axioms calibration_axis_of
#print axioms calibration_move_of
#print axioms calibration_terms
#print axioms calibration_tables_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
