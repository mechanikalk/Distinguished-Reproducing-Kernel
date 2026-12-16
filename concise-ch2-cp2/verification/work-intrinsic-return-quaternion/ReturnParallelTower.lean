import ReturnParallelLabDatum
import ReturnContactClosure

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

open NativeIncidencePlane (Inverse)

/-- Recover the return theorem on both faces and reflection for every forward map. -/
theorem pmx_tower (h : pmx_datum Q) :
    (∀ P, pmx_map Q P → Generation.Parallel Q P) ∧
    ∃ e o M D N,
      let P := ProbeHit Q D
      (pmx_base Q e o M ∧ rg_recur Q M) ∧ sc_pair Q D D ∧ uc_process P e o N ∧
      (((∀ x, ¬ Q x x) ∧ D=Eq ∧ N=M) ∨
       (Q e e ∧ D=po_neg Q o ∧ N=Chain (po_neg Q o) M)) ∧
      (∀ x y z, N x y → IntrinsicSum Q e x z → SameRow Q y z) ∧
      (∀ x n, ∃ i y t, (i=n+1 ∨ i=n+2) ∧ gr_path N x i y ∧ Radial P e t ∧ P y t ∧
        (∀ z, gr_past P N x n z → ¬ P z t) ∧
        ∀ j z, gr_path N x j z → (P z t ↔ j=i)) ∧
      let K := Dual Q e true
      let L := Dual Q e false
      e ≠ o ∧ (∀ x, Origin Q x ↔ x=o) ∧
      rf_solution Q e K L ∧ Equivalent P (Links K) ∧ Equivalent (po_flip P o) (Links L) ∧
      (pmx_base (Links K) e o N ∧ rg_recur (Links K) N) ∧ (pmx_base (Links L) e o (Chain (po_neg P o) N) ∧ rg_recur (Links L) (Chain (po_neg P o) N)) ∧
      (∀ x, ¬ Links K x x) ∧ Links L e e ∧
      (∀ x y z, N x y → IntrinsicSum (Links K) e x z → SameRow (Links K) y z) ∧
      (∀ x y z, Chain (po_neg P o) N x y → Chain (po_neg P o) N y z → SameRow (Links L) x z) ∧
      (∀ n, (∀ z, gr_past P N o n z → gr_past P N o (n+1) z) ∧
        ∃ y u v a b, gr_path N o (n+1) y ∧ gr_past P N o (n+1) y ∧ ¬ gr_past P N o n y ∧
          po_neg P o u a ∧ po_neg P o v b ∧
          (∀ z, (Links K z u ∧ Links K z v ↔ SameRow P y z) ∧
            (Links L z a ∧ Links L z b ↔ SameRow P y z)) ∧
          (∀ j z, gr_path N o j z →
            (Links K z u ∧ Links K z v ↔ j=n+1) ∧ (Links L z a ∧ Links L z b ↔ j=n+1))) ∧
      (∀ x y, (∃ z, K x y z) ∧ ∃ z, L x y z) ∧
      Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) ∧
      pmx_datum (Links K) ∧ pmx_datum (Links L) ∧
      (∀ n m, fold_record K n (fold_record L m (
        pmx_datum Q ∧ (pmx_base Q e o M ∧ rg_recur Q M) ∧ (pmx_base (Links K) e o N ∧ rg_recur (Links K) N) ∧
        (pmx_base (Links L) e o (Chain (po_neg P o) N) ∧ rg_recur (Links L) (Chain (po_neg P o) N)) ∧ rf_solution Q e K L))) ∧
      ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
        let A := Dual R E true
        let B := Dual R E false
        Bridge P R G ∧ G e E ∧ G o O ∧ (∀ p q, SameRow R p q → p=q) ∧
        (∀ s, ir_carry G (Dual Q e s) (Dual R E s)) ∧
        ir_carry_ops G P R e E ∧ Start R E F O ∧
        Partners A B E F O ∧ ReturnsAt A E F O ∧ OrbitSource A E F O ∧
        IntrinsicChart A E F O ∧ PointLogic A ∧ WholeComparison A ∧
        (∀ u, dg_uniform A u ↔ u=E) ∧
        (∀ x, Radial R E x → ∃ t, Times R E F t t x) ∧
        (∀ x, Radial R E x → ¬ Origin R x →
          ∃ y, Radial R E y ∧ ¬ Origin R y ∧ Inverse R E F x y ∧ Inverse R E F y x ∧
            ∀ z, Inverse R E F x z ∨ Inverse R E F z x → z=y) ∧
        (∃ i, AxialPhase (Links A) E F O i) ∧
        (∀ x, ∃ w, Temperature.Response A E F x 3 2 w) := by
  obtain ⟨e,o,M,D,N,p,d,g,side,add,grow,ne,org,s,k,opp,a,b,diag,hit,step,twice,
    ticks,total,q,r,one,two,_,chart⟩ := cpx_tower (pmx_contact_iff.mp h)
  have w := pmx_marked.mpr p
  have left := pmx_marked.mpr a
  have right := pmx_marked.mpr b
  refine ⟨fun _ => pmx_all h,e,o,M,D,N,⟨w.1,w.2.1⟩,d,g,side,add,grow,ne,org,s,k,opp,
    ⟨left.1,left.2.1⟩,⟨right.1,right.2.1⟩,diag,hit,step,twice,ticks,total,q,r,
    pmx_contact_iff.mpr one,pmx_contact_iff.mpr two,?_,chart⟩
  exact cf_register _ ⟨h,⟨w.1,w.2.1⟩,⟨left.1,left.2.1⟩,⟨right.1,right.2.1⟩,s⟩ _ _ _ _ _ s

theorem pmx_membership (Q : X → X → Prop) (P : Prop) (n m : Nat) :
    ((∀ e K L, rf_solution Q e K L → fold_record K n (fold_record L m P)) ↔
      (pmx_datum Q → P)) ∧
    ((∃ e K L, rf_solution Q e K L ∧ fold_record K n (fold_record L m P)) ↔
      pmx_datum Q ∧ P) :=
  ⟨(cpx_membership Q P n m).1.trans (imp_congr pmx_contact_iff.symm Iff.rfl),
    (cpx_membership Q P n m).2.trans (and_congr pmx_contact_iff.symm Iff.rfl)⟩

/-- One solution witnesses the reading law at every proposition and depth.
Its eligible references can be read off one diagonal. -/
theorem pmx_inhabited :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      pmx_datum Q ∧ rf_solution Q e K L ∧ Origin Q o ∧
      (∀ x, (∃ A B, rf_solution Q x A B) ↔ DistinctAxis Q x ∧ L x x o) ∧
      ∀ (P : Prop) n m, fold_record K n (fold_record L m P) ↔ P := by
  obtain ⟨X,Q,e,o,K,L,d,s,z,r,f⟩ := cpx_inhabited
  exact ⟨X,Q,e,o,K,L,pmx_contact_iff.mpr d,s,z,r,f⟩

#print axioms pmx_tower
#print axioms pmx_membership
#print axioms pmx_inhabited
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
