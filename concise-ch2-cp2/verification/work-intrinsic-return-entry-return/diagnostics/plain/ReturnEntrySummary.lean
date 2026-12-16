import ReturnEntryInput
import ReturnEntryClosure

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
theorem ent_literal : Concise.ReturnInput.datum Q ↔ ent_datum Q := Iff.rfl

/-- The compact statement, expressed directly in terms of one binary relation. -/
theorem ent_summary (ok : Concise.ReturnInput.datum Q) :
    ∃ e o a, e ≠ o ∧ a ≠ e ∧ po_neg Q o e a ∧
      let B := ent_kernel Q e
      let P := fun x y => B x y a
      let T := fun x y => B x y e
      let K := Dual Q e true
      let L := Dual Q e false
      (∀ x y, ∃ t, B x y t ∧ ∀ z, B x y z → z=t) ∧
      (∀ x y t, B y x t ↔ Projective.pairing P e x y t) ∧
      Equivalent (Links K) P ∧ Equivalent (Links L) T ∧
      Agree (ent_kernel (Links K) e) B ∧ Agree (ent_kernel (Links L) e) B ∧
      (∀ U V, rf_solution Q e U V ↔ Agree U (Dual P e true) ∧ Agree V (Dual P e false)) ∧
      rf_solution Q e K L ∧ rf_solution (Links K) e K L ∧ rf_solution (Links L) e K L ∧
      Concise.ReturnInput.datum (Links K) ∧ Concise.ReturnInput.datum (Links L) ∧
      Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) := by
  have h := ent_literal.mp ok
  obtain ⟨e,o,M,fr,_⟩ := ent_literal.mp ok
  have s : rf_solution Q e (Dual Q e true) (Dual Q e false) :=
    ent_equation.mpr ⟨⟨h,o,M,fr⟩,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  have base := (ent_marked.mp fr).1
  obtain ⟨a,neg,ne,k,l,pair,iff⟩ := ent_reconstruct fr h
  obtain ⟨r,t,_,_,q,z⟩ := rf_again s
  obtain ⟨u,v⟩ := ent_both s
  exact ⟨e,o,a,(ent_facts base).2.1,ne,neg,(ent_normal base).1,pair,k,l,u,v,iff,s,r,t,
    ent_literal.mpr (ent_equation.mp r).1.1,ent_literal.mpr (ent_equation.mp t).1.1,q,z⟩

open NativeIncidencePlane (Inverse)

/-- Recover the return theorem on both faces and reflection for every forward map. -/
theorem ent_full (h : Concise.ReturnInput.datum Q) :
    (∀ P, pmx_map Q P → Generation.Parallel Q P) ∧
    ∃ e o M D N,
      let P := ProbeHit Q D
      ent_frame Q e o M ∧ sc_pair Q D D ∧ uc_process P e o N ∧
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
      ent_frame (Links K) e o N ∧ ent_frame (Links L) e o (Chain (po_neg P o) N) ∧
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
      Concise.ReturnInput.datum (Links K) ∧ Concise.ReturnInput.datum (Links L) ∧
      (∀ n m, fold_record K n (fold_record L m (
        Concise.ReturnInput.datum Q ∧ ent_frame Q e o M ∧ ent_frame (Links K) e o N ∧
        ent_frame (Links L) e o (Chain (po_neg P o) N) ∧ rf_solution Q e K L))) ∧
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
  exact ent_tower (ent_literal.mp h)

theorem ent_exists :
    ∃ (X : Type) (Q : X → X → Prop), Concise.ReturnInput.datum Q := by
  obtain ⟨X,Q,_,_,_,_,h,_⟩ := ent_inhabited
  exact ⟨X,Q,ent_literal.mpr h⟩

#print axioms ent_literal
#print axioms ent_summary
#print axioms ent_full
#print axioms ent_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
