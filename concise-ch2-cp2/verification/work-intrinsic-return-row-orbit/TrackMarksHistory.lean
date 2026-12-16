import TrackMarksHistoryBridge
import CoordModels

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

/-- Two exhaustive histories. Their actual signed tables also satisfy
    the row reading rule, and both admit the strict counting bound.
    Only the second history realizes a cube root of the doubled unit. -/
theorem tmh_pair :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (U V : Y → Y → Y → Prop)
      (e o f g : X) (i j k l : Y) (M D P : X → X → Prop) (A B C : Y → Y → Prop),
      rw_marked (Links K) e o f M D P ∧ rw_marked (Links U) i j k A B C ∧
      ReturnsAt K e g o ∧ ReturnsAt U i l j ∧
      Concise.ContactInput.readings (Links K) e K L ∧
      Concise.ContactInput.readings (Links U) i U V ∧
      tr_marks (Links K) e o ∧ tr_marks (Links U) i j ∧
      ¬ tx_root (Links K) e o ∧ tx_root (Links U) i j ∧
      (∃ S, cu_history K L e g o S) ∧ ∃ T, cu_history U V i l j T := by
  obtain ⟨X,K,L,e,g,o,S,h,miss,low,_⟩ := mc_first
  obtain ⟨Y,U,V,i,l,j,T,p,hit,high,_⟩ := mc_second
  obtain ⟨f,M,D,P,v,b⟩ := tx_present h.1 h.2.2.2.1
  obtain ⟨k,A,B,C,w,c⟩ := tx_present p.1 p.2.2.2.1
  exact ⟨X,Y,K,L,U,V,e,o,f,g,i,j,k,l,M,D,P,A,B,C,v,w,h.1,p.1,
    tmh_readings v h.1 h.2.2.2.1,tmh_readings w p.1 p.2.2.2.1,
    (trm_bound v h.1.spine (geometry h.1).2.1).mp low,
    (trm_bound w p.1.spine (geometry p.1).2.1).mp high,
    (fun t => miss (b.mpr t)),c.mp hit,⟨S,h⟩,⟨T,p⟩⟩

#print axioms tmh_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
