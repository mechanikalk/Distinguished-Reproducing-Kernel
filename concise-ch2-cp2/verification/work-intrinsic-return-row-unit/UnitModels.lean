import UnitMeasure
import TransportBoundary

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

/-- Both examples survive removal of the period test. In each model
    even an explicit doubled reference fails the stronger marked
    assertion. The value of the cube test still distinguishes them. -/
theorem un_examples :
    ∃ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop)
      (e d : X) (i b : Y) (K L : X → X → X → Prop) (U V : Y → Y → Y → Prop),
      unscaled Q ∧ unscaled R ∧ rax_solution Q e K L ∧ rax_solution R i U V ∧
      (shiftBy Q e e d ∧ un_at Q d ∧ ¬ rw_at Q d) ∧
      (shiftBy R i i b ∧ un_at R b ∧ ¬ rw_at R b) ∧
      ¬ ty_twice Q e K ∧ ty_twice R i U ∧
      pure_record K (pure_record L (unscaled Q ∧ un_at Q d ∧ ¬ rw_at Q d)) ∧
      pure_record U (pure_record V (unscaled R ∧ un_at R b ∧ ¬ rw_at R b)) := by
  obtain ⟨X,Y,Q,R,e,_,_,_,_,_,i,_,_,_,_,_,w,n,miss,hit⟩ := tx_pair
  obtain ⟨d,ee,a⟩ := un_distinction w
  obtain ⟨b,ii,c⟩ := un_distinction n
  have q := un_weaken (ty_build w).1
  have r := un_weaken (ty_build n).1
  exact ⟨X,Y,Q,R,e,d,i,b,_,_,_,_,q,r,rax_solution_iff.mpr (au_build w),
    rax_solution_iff.mpr (au_build n),⟨ee,a⟩,⟨ii,c⟩,fun p => miss ((ty_visible w (tl_pair w)).mp p),
    (ty_visible n (tl_pair n)).mpr hit,(au_both (au_build w)).mpr ⟨q,a⟩,
    (au_both (au_build n)).mpr ⟨r,c⟩⟩

#print axioms un_examples
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
