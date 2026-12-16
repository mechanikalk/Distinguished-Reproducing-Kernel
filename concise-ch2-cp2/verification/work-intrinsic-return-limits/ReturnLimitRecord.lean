import ReturnLimitJoint
import ReturnLimitGrowth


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


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- The conditional comparison, logical cost, return of the doubled
    unit and the finite recording rules on the two actual tables. -/
theorem lim_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
       (lim_table K e ↔ lim_ready K e ∧ lim_wlpo) ∧
       (lim_joint K L e ↔ lim_table K e) ∧
       (lim_table K e → cb_target K e) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (E : Y) C D, rf_solution R E C D → lim_table K e →
         (lim_table C E ↔ ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧
            (∀ y, ∃ x, G x y) ∧ ir_carry G K C ∧ ir_carry G L D)) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp h))
  obtain ⟨_,_,a,b⟩ := (rf_selection (rf_exist.mpr ⟨e,K,L,h⟩)).mp h
  refine (fold n _).1.mpr ((fold m _).2.mpr ⟨a,b,lim_split h,lim_joint_iff h,
    fun c => (lim_necessary h c).2,?_,fold⟩)
  intro Y R E C D j t
  constructor
  · intro u
    obtain ⟨G,d,_,_,k,l,_⟩ := (lim_class h j t).mp u
    exact ⟨G,d.left,d.right,k,l⟩
  rintro ⟨G,i,p,k,_⟩
  exact (lim_table_iff j).mpr ((lub_one h j ((lim_table_iff h).mp t)).mpr ⟨G,i,p,k⟩)

#print axioms lim_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
