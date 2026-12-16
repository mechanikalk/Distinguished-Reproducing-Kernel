import ReturnEntryCubic
import ReturnEntryTower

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
variable {L : X → X → X → Prop}

/-- Same reference, same comparison and both original output tables.
The checks include the rule for reading a recorded proposition. -/
theorem ent_return (s : rf_solution Q e K L) :
    ∀ n m, fold_record K n (fold_record L m (
      ent_datum Q ∧ ent_datum (Links K) ∧ ent_datum (Links L) ∧
      rf_solution Q e K L ∧ rf_solution (Links K) e K L ∧ rf_solution (Links L) e K L ∧
      Agree (ent_kernel (Links K) e) (ent_kernel Q e) ∧
      Agree (ent_kernel (Links L) e) (ent_kernel Q e) ∧
      Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) ∧
      (∀ (Y : Type) (R : Y → Y → Prop), ent_datum R ↔ ∃ E A, rf_solution R E A (cs_face_other A)) ∧
      (∀ j k T, fold_record K j (fold_record L k T) ↔ T))) := by
  obtain ⟨a,b,_,_,q,r⟩ := rf_again s
  obtain ⟨left,right⟩ := ent_both s
  apply cf_register _ _ _ _ _ _ _ s
  exact ⟨(ent_equation.mp s).1.1,(ent_equation.mp a).1.1,(ent_equation.mp b).1.1,
    s,a,b,left,right,q,r,fun _ _ => ent_solution,
    fun j k T => ⟨fun h => fold_read k _ (fold_read j _ h),
      fun p => cf_register T p _ _ _ _ _ s j k⟩⟩

/-- Read the ordered pair directly from a single level of the normalized
comparison. Sufficiency is checked against the original solution predicate. -/
theorem ent_reconstruct (fr : ent_frame Q e o M) (ok : ent_datum Q) :
    ∃ a, po_neg Q o e a ∧ a ≠ e ∧
      let P := fun x y => ent_kernel Q e x y a
      Equivalent (Links (Dual Q e true)) P ∧
      Equivalent (Links (Dual Q e false)) (fun x y => ent_kernel Q e x y e) ∧
      (∀ x y t, ent_kernel Q e y x t ↔ Projective.pairing P e x y t) ∧
      ∀ K L, rf_solution Q e K L ↔ Agree K (Dual P e true) ∧ Agree L (Dual P e false) := by
  have s : rf_solution Q e (Dual Q e true) (Dual Q e false) :=
    ent_equation.mpr ⟨⟨ok,o,M,fr⟩,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  obtain ⟨a,neg,ne,k,l,pair,_⟩ := ent_cubic s (ent_facts (ent_marked.mp fr).1).1
  obtain ⟨_,u,v⟩ := ent_equation.mp (rf_again s).1
  refine ⟨a,neg,ne,k,l,pair,?_⟩
  intro K L
  have pos := fun x y z => (u x y z).trans (k.dual e true x y z)
  have alt := fun x y z => (v x y z).trans (k.dual e false x y z)
  constructor
  · intro g
    obtain ⟨_,r,t⟩ := ent_equation.mp g
    exact ⟨fun x y z => (r x y z).trans (pos x y z),
      fun x y z => (t x y z).trans (alt x y z)⟩
  rintro ⟨r,t⟩
  exact ent_equation.mpr ⟨⟨ok,o,M,fr⟩,fun x y z => (r x y z).trans (pos x y z).symm,
    fun x y z => (t x y z).trans (alt x y z).symm⟩

#print axioms ent_return
#print axioms ent_reconstruct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
