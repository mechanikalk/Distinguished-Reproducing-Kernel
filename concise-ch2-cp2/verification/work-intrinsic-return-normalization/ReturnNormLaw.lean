import ReturnNormPlane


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

/-- A single class of rows suffices. At least one live row is
    sent to its opposite by common reversal. Only such rows have
    to meet the diagonal comparison at the constant label. -/
def nr_test (K : X → X → X → Prop) :=
  (∃ x, nr_reversal K x ∧ ¬ Origin (Links K) x) ∧
    ∃ b e, (∀ z, K b z e) ∧
      ∀ x, nr_reversal K x → ¬ Origin (Links K) x → nr_meet K e x

theorem nr_expand (r : ReturnsAt K e f o) (test : nr_test K) :
    (∃ D, ordered_products r.spine D) ∧
      ∀ x, ∃ w, Temperature.Response K e f x 3 2 w := by
  obtain ⟨⟨x,rev,live⟩,b,h,row,localTest⟩ := test
  have eq := datum_functional r.datum _ _ _ _ (row o) (positive_column r b)
  subst h
  obtain ⟨i,ph⟩ := nr_reversal_unit r localTest rev live
  obtain ⟨A,pa,_⟩ := nr_phase_code r ph
  exact ⟨⟨_,ordered_words r pa (fun _ => (ordered_pair (Links K) e).refl _)⟩,
    nr_global r localTest ph⟩

theorem nr_joint (r : ReturnsAt K e f o) : nr_test K ↔ positive_joint K := by
  apply Iff.trans _ (positive_cycle_iff r).symm
  constructor
  · intro test
    obtain ⟨prod,heat⟩ := nr_expand r test
    exact ⟨(ordered_cycle_products r).mpr prod,heat⟩
  rintro ⟨cycle,heat⟩
  obtain ⟨D,good⟩ := (ordered_cycle_products r).mp cycle
  obtain ⟨A,ph,_⟩ := (ordered_products_iff r D).mp good
  obtain ⟨_,_,ai,_⟩ := A.property
  obtain ⟨_,ij,unit,sign⟩ := ordered_split_axis r.spine ai ph
  have live := Temperature.live_right r.spine unit r.spine.unit
  have rev := (nr_reversal_iff r).mpr
    ⟨_,ij.reverse r.spine,(Seed.moves r.spine.incidence r.spine.moves).commute r.spine.origin sign⟩
  exact ⟨⟨_,rev,live⟩,_,_,r.1.1,fun x _ _ => (nr_meet_iff r).mpr (heat x)⟩

theorem nr_history (r : ReturnsAt K e f o) :
    nr_test K ↔ script_sign_history K :=
  (nr_joint r).trans (script_sign_history_iff r).symm

theorem nr_unmarked : cl_datum K ↔ WholeComparison K ∧ nr_test K := by
  apply cl_exact.trans
  constructor
  · rintro ⟨whole,full⟩
    obtain ⟨_,_,_,r⟩ := comparison_one.mp whole
    exact ⟨whole,(nr_history r).mpr ((cl_iff r).mp full)⟩
  rintro ⟨whole,test⟩
  obtain ⟨_,_,_,r⟩ := comparison_one.mp whole
  exact ⟨whole,(cl_iff r).mpr ((nr_history r).mp test)⟩

#print axioms nr_test
#print axioms nr_expand
#print axioms nr_joint
#print axioms nr_history
#print axioms nr_unmarked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
