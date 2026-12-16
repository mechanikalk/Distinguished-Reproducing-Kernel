import ReturnNextBridge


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

/-- A single increasing history starts from a symmetric two-point
    state, contains every finite batch eventually, and reproduces
    exactly the same two orientations at every step on a fresh row. -/
theorem nx_inf_example :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o b i j : X) (A : Nat → X → Prop),
      ReturnsAt K e f o ∧ Partners K L e f o ∧ nx_return K L ∧
      (∀ m, fold_record K m (nx_return K L ∧ nx_return L K)) ∧
      sy_table K ∧ i≠j ∧ Cycle.OrthogonalOutputs K i j ∧
      ¬ SameRow (Links K) b e ∧ (∀ z, A 0 z ↔ z=e ∨ z=b) ∧
      (∀ a c d, A 0 a → A 0 c → K a c d → K c a d) ∧
      (∀ S : X → Prop, Batch S → ∃ m, ∀ n, m ≤ n → ∀ x, S x → A n x) ∧
      ∀ n, Batch (A n) ∧ cl_larger K (A n) (A (n+1)) ∧ nx_stage K L (A n) (A (n+1)) ∧
        ∃ x y, A (n+1) x ∧ A (n+1) y ∧ A (n+1) i ∧ A (n+1) j ∧
          (∀ z, Growth.Step K (A n) z → ¬ SameRow (Links K) x z) ∧
          ((K x y i ∧ K y x j) ∨ (K x y j ∧ K y x i)) := by
  obtain ⟨r,heat,asym⟩ := Concise.FieldModel.PolarLift.polar_model_total
  have joint := (positive_selection r).mpr ((ordered_thermal_iff r).mp ⟨fun x _ => heat x,asym⟩)
  have test := (sy_table_iff r).mpr ((cl_iff r).mpr ((script_sign_history_iff r).mpr joint))
  let l := Concise.FieldModel.Euclid.complexListing
  let L := Concise.FieldModel.Listing.prod l l
  have du := nx_partner r
  have law := (nx_full du).mpr ((sy_table_iff r).mp test)
  obtain ⟨b,ne,sym,_,history⟩ := sy_history r r.active test
  obtain ⟨A,start,cover,grow⟩ := nx_run du law L.encode L.back
    (Release.insert b (Release.single (Concise.ClaudeModel.pe (F:=Concise.FieldModel.Euclid.Complex)))) ⟨_,.inl rfl⟩
  have steps (n : Nat) := history A (n+1) start (fun k _ => (grow k).2.1) n (Nat.lt_succ_self _)
  obtain ⟨x,y,i,j,_,_,_,xy,yx,diff,ij,_⟩ := steps 0
  have hit : Cycle.OrthogonalOutputs _ i j := ⟨⟨x,y,xy,yx⟩,ij⟩
  refine ⟨_,_,_,_,_,_,b,i,j,A,r,du,law,
    fun m => fold_write r m _ ⟨law,nx_exchange.mp law⟩,test,diff,hit,ne,?_,?_,
    fun _ h => nx_inf_capture A cover (fun k => (grow k).2.1) h,?_⟩
  · rw [start]
    exact fun _ => Iff.rfl
  · rw [start]
    exact sym
  intro n
  obtain ⟨u,v,_,_,au,av,fresh,_,_,_,_,read⟩ := steps n
  exact ⟨(grow n).1,(grow n).2.1,(grow n).2.2,u,v,au,av,(read i j hit).1,
    (read j i ⟨⟨y,x,yx,xy⟩,links_swap ij⟩).1,fresh,(read i j hit).2⟩

#print axioms nx_inf_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
