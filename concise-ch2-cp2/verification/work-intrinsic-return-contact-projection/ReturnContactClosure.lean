import ReturnContactTower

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
theorem cpx_record (s : rf_solution Q e K L) :
    ∃ o M D N,
      let P := ProbeHit Q D
      ∀ n m, fold_record K n (fold_record L m (
        cpx_datum Q ∧ cpx_datum (Links K) ∧ cpx_datum (Links L) ∧
        (cpx_base Q e o M ∧ rg_recur Q M) ∧ (cpx_base (Links K) e o N ∧ rg_recur (Links K) N) ∧
        (cpx_base (Links L) e o (Chain (po_neg P o) N) ∧ rg_recur (Links L) (Chain (po_neg P o) N)) ∧
        sc_pair Q D D ∧ Equivalent P (Links K) ∧ Equivalent (po_flip P o) (Links L) ∧
        Origin Q o ∧ SumLaws Q o ∧ po_map Q o ∧ rf_solution Q e K L ∧
        (∀ n, (∀ z, gr_past P N o n z → gr_past P N o (n+1) z) ∧
          ∃ y u v a b, gr_path N o (n+1) y ∧ gr_past P N o (n+1) y ∧ ¬ gr_past P N o n y ∧
            po_neg P o u a ∧ po_neg P o v b ∧
            (∀ z, (Links K z u ∧ Links K z v ↔ SameRow P y z) ∧
              (Links L z a ∧ Links L z b ↔ SameRow P y z)) ∧
            (∀ j z, gr_path N o j z →
              (Links K z u ∧ Links K z v ↔ j=n+1) ∧ (Links L z a ∧ Links L z b ↔ j=n+1))) ∧
        (∀ x, (∃ A B, rf_solution Q x A B) ↔ DistinctAxis Q x ∧ L x x o) ∧
        (∀ (Y : Type) (R : Y → Y → Prop), cpx_datum R ↔
          ∃ E A, rf_solution R E A (cs_face_other A)) ∧
        (∀ j k T, fold_record K j (fold_record L k T) ↔ T))) := by
  obtain ⟨q,k,l,o,M,D,N,h,d,proc,u,v,a,b,_⟩ := oc_again s
  obtain ⟨w,z,point⟩ := oc_point s
  obtain ⟨_,zero,_,g⟩ := oc_source h
  have eq := ((cf_empty g).2 w).mp z
  subst w
  refine ⟨o,M,D,N,?_⟩
  apply cf_register _ _ _ _ _ _ _ s
  refine ⟨cpx_exact.mpr (rdr_exact.mpr q),cpx_exact.mpr (rdr_exact.mpr k),cpx_exact.mpr (rdr_exact.mpr l),
    cpx_marked.mpr h,cpx_marked.mpr a,cpx_marked.mpr b,d,u,v,zero,cf_addition g,cf_opposite g,s,
    rdr_ticks proc u v,
    fun x => (point x).2.2.2.2,fun _ _ => cpx_solution,?_⟩
  exact fun j k T => ⟨fun p => fold_read k _ (fold_read j _ p),
    fun p => cf_register T p _ _ _ _ _ s j k⟩

theorem cpx_membership (Q : X → X → Prop) (P : Prop) (n m : Nat) :
    ((∀ e K L, rf_solution Q e K L → fold_record K n (fold_record L m P)) ↔
      (cpx_datum Q → P)) ∧
    ((∃ e K L, rf_solution Q e K L ∧ fold_record K n (fold_record L m P)) ↔
      cpx_datum Q ∧ P) :=
  ⟨(oc_membership Q P n m).1.trans (imp_congr (cpx_exact.trans rdr_exact).symm Iff.rfl),
    (oc_membership Q P n m).2.trans (and_congr (cpx_exact.trans rdr_exact).symm Iff.rfl)⟩

/-- One solution witnesses the reading law at every proposition and depth.
Its eligible references can be read off one diagonal. -/
theorem cpx_inhabited :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      cpx_datum Q ∧ rf_solution Q e K L ∧ Origin Q o ∧
      (∀ x, (∃ A B, rf_solution Q x A B) ↔ DistinctAxis Q x ∧ L x x o) ∧
      ∀ (P : Prop) n m, fold_record K n (fold_record L m P) ↔ P := by
  obtain ⟨X,Q,e,_,K,L,d,s,_,_,f⟩ := oc_inhabited
  obtain ⟨o,z,r⟩ := oc_point s
  exact ⟨X,Q,e,o,K,L,cpx_exact.mpr (rdr_exact.mpr d),s,z,fun x => (r x).2.2.2.2,f⟩

#print axioms cpx_record
#print axioms cpx_membership
#print axioms cpx_inhabited
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
