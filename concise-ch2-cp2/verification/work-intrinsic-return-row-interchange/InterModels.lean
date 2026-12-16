import InterTables
import InterCounter
import UnitModels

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

open Concise.ContactInput

/-- A concrete failure of the whole reconstruction after deleting
    the nonblank condition. Even changing all five witnesses fails. -/
theorem ixc_failure :
    ∃ (X : Type) (Q : X → X → Prop) (e o f : X) (M P : X → X → Prop),
      il_thin Q e o f M P ∧ ¬ transverse Q ∧ ¬ ∃ a K L, rax_solution Q a K L := by
  obtain ⟨X,Q,e,o,f,M,P,h,bad⟩ := il_counter
  have no := fun w => bad (ixc_literal.mp w)
  exact ⟨X,Q,e,o,f,M,P,h,no,fun ⟨_,_,_,s⟩ => no (ixc_solution.mp s).1⟩

/-- The datum, its recovery, and the equivalence between the old and
    new tests are recorded together in two concrete solutions. -/
theorem ixc_examples :
    ∃ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop)
      (e : X) (i : Y) (K L : X → X → X → Prop) (U V : Y → Y → Y → Prop),
      transverse Q ∧ transverse R ∧ rax_solution Q e K L ∧ rax_solution R i U V ∧
      ¬ ty_twice Q e K ∧ ty_twice R i U ∧
      pure_record K (pure_record L (transverse Q ∧ rows Q ∧ (transverse Q ↔ rows Q))) ∧
      pure_record U (pure_record V (transverse R ∧ rows R ∧ (transverse R ↔ rows R))) := by
  obtain ⟨X,Y,Q,R,e,_,i,_,K,L,U,V,q,r,s,t,_,_,miss,hit,_⟩ := un_examples
  have a := ixc_weaken q
  have b := ixc_weaken r
  exact ⟨X,Y,Q,R,e,i,K,L,U,V,a,b,s,t,miss,hit,
    (au_both (rax_solution_iff.mp s)).mpr ⟨a,ixc_rows a,ixc_iff⟩,
    (au_both (rax_solution_iff.mp t)).mpr ⟨b,ixc_rows b,ixc_iff⟩⟩

#print axioms ixc_failure
#print axioms ixc_examples
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
