import RHCalibrationTransfer
import RHCalibrationFaces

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



/-- The two response tables are evaluated from a single ternary
    agreement predicate and a unit name. All blank names participate. -/
def CalFirst (E : X → X → X → Prop) (e x y z : X) :=
  ∃ o, CalFull E o ∧ CalCompact (CalAxis E) E e o x y z

def CalSecond (E : X → X → X → Prop) (e x y z : X) :=
  ∃ o, CalFull E o ∧ CalPartner (CalAxis E) E e o x y z

/-- Any recovered blank gives the same answers to both evaluations.
    A unit name may likewise be replaced by any name of its row. -/
theorem calibration_at (s : rax_solution Q e K L)
    (read : ∀ k x y, E k x y ↔ Contact.Agree Q k x y)
    (unit : CalRow E e i) (zero : CalFull E a) :
    (∀ x y z, CalCompact (CalAxis E) E i a x y z ↔ K x y z) ∧
    (∀ x y z, CalPartner (CalAxis E) E i a x y z ↔ L x y z) := by
  have ei := calibration_row.mp (show CalRow (Contact.Agree Q) e i from
    fun k => (read k e i).mp (unit k))
  have sol := hs_rebase_solution s ei
  obtain ⟨o,f,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have oa := am_rev ((am_is_zero w).mp
    ((calibration_full w).mp ((calibration_full_of read).mp zero)))
  have p := rw_across (dc_rows w.1) (show SameRow Q i i from am_refl) oa
    (show SameRow Q f f from am_refl) w
  have ref : rax_solution Q i (ac_compact Q i a) (ac_partner Q i a) :=
    rax_solution_iff.mpr (au_build p)
  obtain ⟨k,l⟩ := rax_same_mark ref sol
  obtain ⟨first,second⟩ := calibration_tables_of p read
  exact ⟨fun x y z => (first x y z).trans (k x y z),
    fun x y z => (second x y z).trans (l x y z)⟩

theorem calibration_return (s : rax_solution Q e K L)
    (read : ∀ k x y, E k x y ↔ Contact.Agree Q k x y) (unit : CalRow E e i) :
    (∀ x y z, CalFirst E i x y z ↔ K x y z) ∧
    (∀ x y z, CalSecond E i x y z ↔ L x y z) := by
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have zero := (calibration_full_of read).mpr ((calibration_full w).mpr (ra_origin w))
  obtain ⟨first,second⟩ := calibration_at s read unit zero
  exact ⟨fun x y z => ⟨fun ⟨_,h,r⟩ => ((calibration_at s read unit h).1 x y z).mp r,
      fun k => ⟨o,zero,(first x y z).mpr k⟩⟩,
    fun x y z => ⟨fun ⟨_,h,r⟩ => ((calibration_at s read unit h).2 x y z).mp r,
      fun l => ⟨o,zero,(second x y z).mpr l⟩⟩⟩

/-- Under identical directional agreement, equality of both complete
    tables is equivalent to agreement of the unit row. -/
theorem calibration_unique (s : rax_solution Q e K L) (r : rax_solution R i U V)
    (read : ∀ k x y, Contact.Agree Q k x y ↔ Contact.Agree R k x y) :
    Contact.Row Q e i ↔ (∀ x y z, K x y z ↔ U x y z) ∧ (∀ x y z, L x y z ↔ V x y z) := by
  constructor
  · intro row
    have one : CalRow (Contact.Agree Q) i i := fun _ _ _ => Iff.rfl
    obtain ⟨k,l⟩ := calibration_return s (fun _ _ _ => Iff.rfl) (calibration_row.mpr row)
    obtain ⟨u,v⟩ := calibration_return r read one
    exact ⟨fun x y z => (k x y z).symm.trans (u x y z),
      fun x y z => (l x y z).symm.trans (v x y z)⟩
  rintro ⟨first,_⟩
  obtain ⟨a,row⟩ := (hs_common_unit r).1.mpr (show SameRow R i i from am_refl)
  exact (hs_common_unit s).1.mp ⟨a,fun y => (first a y i).mpr (row y)⟩

/-- Read the unit from any constant row of either face. Re-evaluation
    through the directional agreement of either face yields both. -/
theorem calibration_either (s : rax_solution Q e K L)
    (unit : hs_unit K i ∨ hs_unit L i)
    (src : Equivalent R (Links K) ∨ Equivalent R (Links L)) :
    (∀ x y z, CalFirst (Contact.Agree R) i x y z ↔ K x y z) ∧
    (∀ x y z, CalSecond (Contact.Agree R) i x y z ↔ L x y z) := by
  have input := (hs_input_faces s).mpr src
  have read := (calibration_inputs input).2
  have back := (calibration_inputs s).2
  have ei := unit.elim (hs_common_unit input).1.mp (hs_common_unit input).2.mp
  exact calibration_return s (fun k x y => (read k x y).trans (back k x y).symm)
    (calibration_row.mpr ei)

#print axioms CalFirst
#print axioms CalSecond
#print axioms calibration_at
#print axioms calibration_return
#print axioms calibration_unique
#print axioms calibration_either
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
