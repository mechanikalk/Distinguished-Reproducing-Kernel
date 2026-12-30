import RHCalibrationReturn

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



/-- At one unit, directional agreement leaves exactly the two
    contact relations of the same object among admitted inputs. -/
theorem calibration_fibre (s : rax_solution Q e K L) :
    (rw_at R e ∧ ∀ k x y, Contact.Agree R k x y ↔ Contact.Agree Q k x y) ↔
    Equivalent R (Links K) ∨ Equivalent R (Links L) := by
  constructor
  · rintro ⟨atR,eq⟩
    obtain ⟨U,V,r⟩ := un_support.mp atR
    obtain ⟨first,second⟩ := (calibration_unique r s eq).mp (fun _ => Iff.rfl)
    exact (hs_input_faces s).mp (hs_replace_tables r
      (fun x y z => (first x y z).symm) (fun x y z => (second x y z).symm))
  intro side
  have r := (hs_input_faces s).mpr side
  exact ⟨(hs_literal_solution.mp r).1,fun k x y =>
    ((calibration_inputs r).2 k x y).trans ((calibration_inputs s).2 k x y).symm⟩

theorem calibration_sign (s : rax_solution Q e K L)
    (atR : rw_at R e) (eq : ∀ k x y, Contact.Agree R k x y ↔ Contact.Agree Q k x y) :
    (R e e ↔ Equivalent R (Links L)) ∧ (¬ R e e ↔ Equivalent R (Links K)) := by
  obtain ⟨off,onL⟩ := hs_face_order s
  have side := (calibration_fibre s).mp ⟨atR,eq⟩
  exact ⟨⟨fun h => side.resolve_left (fun d => off ((d e e).mp h)),fun d => (d e e).mpr onL⟩,
    ⟨fun h => side.resolve_right (fun d => h ((d e e).mpr onL)),fun d h => off ((d e e).mp h)⟩⟩

/-- These two computations receive just one table. No origin,
    assignment of marks, auxiliary relation or feedback proof is passed. -/
def RecoverFirst (T : X → X → X → Prop) (x y z : X) :=
  ∃ i, hs_unit T i ∧ CalFirst (Contact.Agree (Links T)) i x y z

def RecoverSecond (T : X → X → X → Prop) (x y z : X) :=
  ∃ i, hs_unit T i ∧ CalSecond (Contact.Agree (Links T)) i x y z

theorem calibration_one (s : rax_solution Q e K L) (which : U=K ∨ U=L) :
    (∀ x y z, RecoverFirst U x y z ↔ K x y z) ∧
    (∀ x y z, RecoverSecond U x y z ↔ L x y z) := by
  have any (i : X) (unit : hs_unit U i) :
      (∀ x y z, CalFirst (Contact.Agree (Links U)) i x y z ↔ K x y z) ∧
      (∀ x y z, CalSecond (Contact.Agree (Links U)) i x y z ↔ L x y z) := by
    rcases which with rfl|rfl
    · exact calibration_either s (.inl unit) (.inl (fun _ _ => Iff.rfl))
    exact calibration_either s (.inr unit) (.inr (fun _ _ => Iff.rfl))
  have origin : hs_unit U e := by
    rcases which with rfl|rfl
    · exact (hs_common_unit s).1.mpr am_refl
    exact (hs_common_unit s).2.mpr am_refl
  exact ⟨fun x y z => ⟨fun ⟨i,u,h⟩ => ((any i u).1 x y z).mp h,
      fun p => ⟨e,origin,((any e origin).1 x y z).mpr p⟩⟩,
    fun x y z => ⟨fun ⟨i,u,h⟩ => ((any i u).2 x y z).mp h,
      fun p => ⟨e,origin,((any e origin).2 x y z).mpr p⟩⟩⟩

/-- The two new tables can immediately serve as the input pair again. -/
theorem calibration_repeat (s : rax_solution Q e K L) (which : U=K ∨ U=L) :
    rax_solution Q e (RecoverFirst U) (RecoverSecond U) ∧
    (∀ x y z, RecoverFirst (RecoverSecond U) x y z ↔ K x y z) ∧
    (∀ x y z, RecoverSecond (RecoverFirst U) x y z ↔ L x y z) := by
  obtain ⟨k,l⟩ := calibration_one s which
  have r := hs_replace_tables s k l
  exact ⟨r,fun x y z => ((calibration_one r (.inr rfl)).1 x y z).trans (k x y z),
    fun x y z => ((calibration_one r (.inl rfl)).2 x y z).trans (l x y z)⟩

#print axioms calibration_fibre
#print axioms calibration_sign
#print axioms RecoverFirst
#print axioms RecoverSecond
#print axioms calibration_one
#print axioms calibration_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
