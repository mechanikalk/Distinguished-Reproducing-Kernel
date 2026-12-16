import ReturnContactDiagonal
import ReturnProbeFreeze
import ReturnProbeSeparation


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

/-- The diagonal criterion and the marked frames occur together
inside both faces, including their own reading rule. -/
theorem oc_record (s : rf_solution Q e K L) :
    ∃ o M D N,
      let P := ProbeHit Q D
      ∀ n m, fold_record K n (fold_record L m (
        oc_datum Q ∧ oc_datum (Links K) ∧ oc_datum (Links L) ∧
        oc_frame Q e o M ∧ oc_frame (Links K) e o N ∧
        oc_frame (Links L) e o (Chain (po_neg P o) N) ∧
        sc_pair Q D D ∧ Equivalent P (Links K) ∧ Equivalent (po_flip P o) (Links L) ∧
        Origin Q o ∧ SumLaws Q o ∧ po_map Q o ∧ rf_solution Q e K L ∧
        (∀ x, (∃ A B, rf_solution Q x A B) ↔ DistinctAxis Q x ∧ L x x o) ∧
        (∀ (Y : Type) (R : Y → Y → Prop), oc_datum R ↔
          ∃ E A, rf_solution R E A (cs_face_other A)) ∧
        (∀ j k T, fold_record K j (fold_record L k T) ↔ T))) := by
  obtain ⟨q,k,l,o,M,D,N,h,d,_,u,v,a,b,_⟩ := oc_again s
  obtain ⟨w,z,point⟩ := oc_point s
  obtain ⟨_,zero,_,g⟩ := oc_source h
  have eq := ((cf_empty g).2 w).mp z
  subst w
  refine ⟨o,M,D,N,?_⟩
  apply cf_register _ _ _ _ _ _ _ s
  refine ⟨q,k,l,h,a,b,d,u,v,zero,cf_addition g,cf_opposite g,s,
    fun x => (point x).2.2.2.2,fun _ _ => oc_solution,?_⟩
  exact fun j k T => ⟨fun p => fold_read k _ (fold_read j _ p),
    fun p => cf_register T p _ _ _ _ _ s j k⟩

theorem oc_membership (Q : X → X → Prop) (P : Prop) (n m : Nat) :
    ((∀ e K L, rf_solution Q e K L → fold_record K n (fold_record L m P)) ↔
      (oc_datum Q → P)) ∧
    ((∃ e K L, rf_solution Q e K L ∧ fold_record K n (fold_record L m P)) ↔
      oc_datum Q ∧ P) :=
  ⟨(cf_membership Q P n m).1.trans (imp_congr oc_exact.symm Iff.rfl),
    (cf_membership Q P n m).2.trans (and_congr oc_exact.symm Iff.rfl)⟩

/-- An unconditional common solution for all propositions and depths.
Its eligible references can be read off one diagonal. -/
theorem oc_inhabited :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      oc_datum Q ∧ rf_solution Q e K L ∧ Origin Q o ∧
      (∀ x, (∃ A B, rf_solution Q x A B) ↔ DistinctAxis Q x ∧ L x x o) ∧
      ∀ (P : Prop) n m, fold_record K n (fold_record L m P) ↔ P := by
  obtain ⟨X,Q,e,K,L,d,s,f⟩ := cf_one_solution
  obtain ⟨o,z,r⟩ := oc_point s
  exact ⟨X,Q,e,o,K,L,oc_exact.mpr d,s,z,fun x => (r x).2.2.2.2,f⟩

/-- The broader joint completion test can still fail. -/
theorem oc_missing :
    ∃ (X : Type) (Q : X → X → Prop) (e f o i : X),
      oc_datum Q ∧ rf_law Q e o ∧ Start Q e f o ∧ AxialPhase Q e f o i ∧
      hr_unbounded Q e f ∧ ¬ (hr_hit Q e o ∧ sd_fixed Q e f o) := by
  obtain ⟨X,Q,e,f,o,i,d,h⟩ := cf_missing
  exact ⟨X,Q,e,f,o,i,oc_exact.mpr d,h⟩

/-- Two solutions disagree about an interior comparison at twice the unit. -/
theorem oc_examples :
    ∃ (X Y : Type) (K : X → X → X → Prop) (C : Y → Y → Y → Prop)
      (e f d : X) (E F b : Y),
      oc_datum (Links K) ∧ oc_datum (Links C) ∧
      rf_solution (Links K) e K (cs_face_other K) ∧
      rf_solution (Links C) E C (cs_face_other C) ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E b ∧
      ¬ bs_open (Links K) (cs_face_other K) d ∧ bs_open (Links C) (cs_face_other C) b := by
  obtain ⟨X,Y,K,C,e,f,d,E,F,b,p,q,h⟩ := cf_examples
  exact ⟨X,Y,K,C,e,f,d,E,F,b,oc_exact.mpr p,oc_exact.mpr q,h⟩

#print axioms oc_record
#print axioms oc_membership
#print axioms oc_inhabited
#print axioms oc_missing
#print axioms oc_examples
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
