import ReturnReadingHistory
import ReturnOrbitClosure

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
theorem rdr_record (s : rf_solution Q e K L) :
    ∃ o M D N,
      let P := ProbeHit Q D
      ∀ n m, fold_record K n (fold_record L m (
        rdr_datum Q ∧ rdr_datum (Links K) ∧ rdr_datum (Links L) ∧
        (rdr_base Q e o M ∧ rg_recur Q M) ∧ (rdr_base (Links K) e o N ∧ rg_recur (Links K) N) ∧
        (rdr_base (Links L) e o (Chain (po_neg P o) N) ∧ rg_recur (Links L) (Chain (po_neg P o) N)) ∧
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
        (∀ (Y : Type) (R : Y → Y → Prop), rdr_datum R ↔
          ∃ E A, rf_solution R E A (cs_face_other A)) ∧
        (∀ j k T, fold_record K j (fold_record L k T) ↔ T))) := by
  obtain ⟨q,k,l,o,M,D,N,h,d,proc,u,v,a,b,_⟩ := oc_again s
  obtain ⟨w,z,point⟩ := oc_point s
  obtain ⟨_,zero,_,g⟩ := oc_source h
  have eq := ((cf_empty g).2 w).mp z
  subst w
  refine ⟨o,M,D,N,?_⟩
  apply cf_register _ _ _ _ _ _ _ s
  refine ⟨rdr_exact.mpr q,rdr_exact.mpr k,rdr_exact.mpr l,
    rdr_marked.mpr h,rdr_marked.mpr a,rdr_marked.mpr b,d,u,v,zero,cf_addition g,cf_opposite g,s,
    rdr_ticks proc u v,
    fun x => (point x).2.2.2.2,fun _ _ => rdr_solution,?_⟩
  exact fun j k T => ⟨fun p => fold_read k _ (fold_read j _ p),
    fun p => cf_register T p _ _ _ _ _ s j k⟩

theorem rdr_membership (Q : X → X → Prop) (P : Prop) (n m : Nat) :
    ((∀ e K L, rf_solution Q e K L → fold_record K n (fold_record L m P)) ↔
      (rdr_datum Q → P)) ∧
    ((∃ e K L, rf_solution Q e K L ∧ fold_record K n (fold_record L m P)) ↔
      rdr_datum Q ∧ P) :=
  ⟨(oc_membership Q P n m).1.trans (imp_congr rdr_exact.symm Iff.rfl),
    (oc_membership Q P n m).2.trans (and_congr rdr_exact.symm Iff.rfl)⟩

/-- One solution witnesses the reading law at every proposition and depth.
Its eligible references can be read off one diagonal. -/
theorem rdr_inhabited :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      rdr_datum Q ∧ rf_solution Q e K L ∧ Origin Q o ∧
      (∀ x, (∃ A B, rf_solution Q x A B) ↔ DistinctAxis Q x ∧ L x x o) ∧
      ∀ (P : Prop) n m, fold_record K n (fold_record L m P) ↔ P := by
  obtain ⟨X,Q,e,_,K,L,d,s,_,_,f⟩ := oc_inhabited
  obtain ⟨o,z,r⟩ := oc_point s
  exact ⟨X,Q,e,o,K,L,rdr_exact.mpr d,s,z,fun x => (r x).2.2.2.2,f⟩

/-- The broader joint completion test can still fail. -/
theorem rdr_missing :
    ∃ (X : Type) (Q : X → X → Prop) (e f o i : X),
      rdr_datum Q ∧ rf_law Q e o ∧ Start Q e f o ∧ AxialPhase Q e f o i ∧
      hr_unbounded Q e f ∧ ¬ (hr_hit Q e o ∧ sd_fixed Q e f o) := by
  obtain ⟨X,Q,e,f,o,i,d,h⟩ := oc_missing
  exact ⟨X,Q,e,f,o,i,rdr_exact.mpr d,h⟩

/-- Two solutions disagree about an interior comparison at twice the unit. -/
theorem rdr_examples :
    ∃ (X Y : Type) (K : X → X → X → Prop) (C : Y → Y → Y → Prop)
      (e f d : X) (E F b : Y),
      rdr_datum (Links K) ∧ rdr_datum (Links C) ∧
      rf_solution (Links K) e K (cs_face_other K) ∧
      rf_solution (Links C) E C (cs_face_other C) ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E b ∧
      ¬ bs_open (Links K) (cs_face_other K) d ∧ bs_open (Links C) (cs_face_other C) b := by
  obtain ⟨X,Y,K,C,e,f,d,E,F,b,p,q,h⟩ := oc_examples
  exact ⟨X,Y,K,C,e,f,d,E,F,b,rdr_exact.mpr p,rdr_exact.mpr q,h⟩


/-- Growth seen from the origin alone does not fix the reference.
The very same table supports a second mark satisfying all the other
tests. There it has a frozen trajectory and no isolated lost return. -/
theorem rdr_bad_mark :
    ∃ (X : Type) (Q : X → X → Prop) (e o a : X) (M N : X → X → Prop),
      rdr_datum Q ∧ rdr_base Q e o M ∧ rg_recur Q M ∧
      (∀ x y, M x y → ¬ SameRow Q x y) ∧
      Radial Q e a ∧ a≠e ∧ rdr_base Q a o N ∧
      (∀ n, ∃ z, gr_past Q N o (n+1) z ∧ ¬ gr_past Q N o n z) ∧
      ¬ rg_recur Q N ∧
      (∃ x, Radial Q a x ∧ N x x ∧ ∀ n y, gr_path N x n y → SameRow Q x y) ∧
      (∀ y z w k, N y z → N z w → Q y k → ¬ Q z k → Q w k → False) := by
  obtain ⟨X,R,e,_,_,_,_,s,_⟩ := rdr_inhabited
  obtain ⟨_,_,_,o,_,D,M,_,_,h,_⟩ := oc_again s
  let Q := ProbeHit R D
  have g := uc_equivalent.mp h
  have plain := oc_backward (cf_plain h.1)
  have datum : oc_datum Q := ⟨(oc_products plain).mpr h.2,e,o,M,plain⟩
  obtain ⟨a,N,ra,ne,sym,st,free,turns,_,grow,still,_⟩ := mt_freeze g
  have zero := (uc_stage h.1).2.1
  have frame := rdr_restore sym st zero turns
  have bad : ¬ rg_recur Q N := by
    intro recurs
    obtain ⟨x,_,xx,_⟩ := still
    have clean := mt_clean h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2
    exact clean a (rg_stop (rdr_geometry frame).2.2 recurs xx).2
  exact ⟨X,Q,e,o,a,M,N,rdr_exact.mpr datum,(rdr_marked.mpr plain).1,
    (rdr_marked.mpr plain).2,mt_unstopped g,ra,ne,frame,grow,bad,(rdr_frozen frame).mp bad⟩

#print axioms rdr_record
#print axioms rdr_membership
#print axioms rdr_inhabited
#print axioms rdr_missing
#print axioms rdr_examples
#print axioms rdr_bad_mark
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
