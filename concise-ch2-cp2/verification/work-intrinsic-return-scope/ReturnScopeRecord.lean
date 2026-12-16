import ReturnMeetTower
import ReturnMeetExamples

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Existence of a solution recording a claim has exactly two components.
No selection of a canonical solution is needed. -/
theorem scp_some (Q : X → X → Prop) (P : Prop) (n m : Nat) :
    (∃ e K L, rf_solution Q e K L ∧ fold_record K n (fold_record L m P)) ↔
      mt_datum Q ∧ P := by
  constructor
  · rintro ⟨e,K,L,h,r⟩
    obtain ⟨o,D,M,sy,d,g⟩ := (mt_equation.mp h).1
    exact ⟨⟨sy,e,o,D,M,d,g⟩,fold_read m P (fold_read n _ r)⟩
  rintro ⟨q,p⟩
  obtain ⟨e,K,h⟩ := mt_solution.mp q
  have f := po_fold (ev_solution_iff.mp (rf_solution_iff.mp h))
  exact ⟨e,K,cs_face_other K,h,(f n _).1.mpr ((f m _).2.mpr p)⟩

/-- A claim holds on every solution over Q exactly when it follows
from the datum on Q. This includes relations admitting no solution. -/
theorem scp_every (Q : X → X → Prop) (P : Prop) (n m : Nat) :
    (∀ e K L, rf_solution Q e K L → fold_record K n (fold_record L m P)) ↔
      (mt_datum Q → P) := by
  constructor
  · intro all d
    obtain ⟨e,K,h⟩ := mt_solution.mp d
    exact fold_read m _ (fold_read n _ (all e K _ h))
  intro rule e K L h
  obtain ⟨o,D,M,sy,d,g⟩ := (mt_equation.mp h).1
  have f := po_fold (ev_solution_iff.mp (rf_solution_iff.mp h))
  exact (f n _).1.mpr ((f m _).2.mpr (rule ⟨sy,e,o,D,M,d,g⟩))

/-- One cannot eliminate an arbitrary premise by recording the
conditional as a theorem. This equivalence holds on each fixed solution. -/
theorem scp_discharge {L : X → X → X → Prop} (s : rf_solution Q e K L)
    (H : Prop) (n m : Nat) :
    (∀ P : Prop, fold_record K n (fold_record L m (H → P)) → P) ↔ H := by
  have f := po_fold (ev_solution_iff.mp (rf_solution_iff.mp s))
  constructor
  · exact fun use => use H ((f n _).1.mpr ((f m _).2.mpr (fun h => h)))
  exact fun h P recorded => (fold_read m _ (fold_read n _ recorded)) h

/-- A closed witness excludes vacuity. It constructs one solution and
records its datum without any premise on a relation or a field. -/
theorem scp_inhabited :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop), mt_datum Q ∧ rf_solution Q e K L ∧
      (∀ n m, fold_record K n (fold_record L m (mt_datum Q))) ∧
      ∀ n m (H : Prop), (∀ P : Prop, fold_record K n (fold_record L m (H → P)) → P) ↔ H := by
  obtain ⟨X,Q,_,_,_,_,d,_⟩ := mt_missing
  obtain ⟨e,K,s⟩ := mt_solution.mp d
  exact ⟨X,Q,e,K,_,d,s,fun n m => (scp_every Q _ n m).mpr (fun h => h) e K _ s,
    fun n m H => scp_discharge s H n m⟩

#print axioms scp_some
#print axioms scp_every
#print axioms scp_discharge
#print axioms scp_inhabited
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
