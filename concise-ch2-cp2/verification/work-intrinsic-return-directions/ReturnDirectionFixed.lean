import ReturnDirectionPolar


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}

/-- A single unmarked table. The second clause quantifies only over
    observable paired motions which are involutions on directions. -/
def dr_law (K : X → X → X → Prop) :=
  (∃ L, FullReply K L ∧ Expands K L) ∧ dr_test K

theorem dr_fixed : dr_law K ↔ it_law K := by
  constructor
  · rintro ⟨rep,t⟩
    obtain ⟨_,_,_,r,_⟩ := dr_kernels rep
    exact ⟨rep,(it_ball_iff r).mpr (dr_test_full r t)⟩
  rintro ⟨rep,g⟩
  obtain ⟨_,_,_,r,_⟩ := dr_kernels rep
  exact ⟨rep,(dr_restricted r).mpr (dr_eigen r ((it_ball_iff r).mp g))⟩

theorem dr_selection : dr_law K ↔ Thin (Links K) ∧ ∃ e L, it_run (Links K) e K L :=
  dr_fixed.trans it_link

theorem dr_joint (h : fj_cell Q e o K) :
    (dr_law K ↔ fj_datum Q) ∧ (dr_test K ↔ fj_twice Q e o) ∧
    (dr_spectral (sh_table K) ↔ it_patch K (UnitInterior (Links K))) := by
  obtain ⟨_,r,_,two⟩ := it_answer h
  exact ⟨dr_fixed.trans (it_motion h).2.2,
    (dr_restricted r).trans ((dr_iff r).trans two.symm),
    (dr_polar_test (sh_partner r)).symm.trans ((dr_iff r).trans (it_ball_iff r).symm)⟩

/-- The same finite record contains the recovery rules, the formulas,
    the symmetry comparison and the rule for reading these records. -/
theorem dr_record (h : dr_law K) (n : Nat) :
    fold_record K n
      (dr_law K ∧ dr_spectral K ∧ dr_spectral (sh_table K) ∧
       (∃ e, (∀ a, dg_uniform K a ↔ a=e) ∧ Agree K (Dual (Links K) e true) ∧
         Agree (sh_table K) (Dual (Links K) e false)) ∧
       (∀ M N, dr_pair K M N ↔ dr_pair (sh_table K) M N) ∧
       (∀ (Y : Type) (A : Y → Y → Y → Prop),
         dr_law A ↔ Thin (Links A) ∧ ∃ i B, it_run (Links A) i A B) ∧
       (∀ j P, fold_record K j P ↔ P)) := by
  obtain ⟨e,_,_,r,un,k,l,_⟩ := dr_kernels h.1
  have all := (dr_restricted r).mp h.2
  have du := sh_partner r
  exact fold_write r n _ ⟨h,all,(dr_polar_test du).mp all,⟨e,un,k,l⟩,
    fun _ _ => dr_partners du,fun _ _ => dr_selection,
    fun j P => ⟨fold_read j P,fold_write r j P⟩⟩

#print axioms dr_law
#print axioms dr_fixed
#print axioms dr_selection
#print axioms dr_joint
#print axioms dr_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
