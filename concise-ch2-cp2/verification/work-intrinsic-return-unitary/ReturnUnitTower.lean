import ReturnUnitDatum
import ReturnScopeRecord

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

/-- Recovery from the reduced datum alone. -/
theorem uc_tower (h : uc_datum Q) :
    ∃ e o D M,
      let P := ProbeHit Q D
      let K := Dual Q e true
      let L := Dual Q e false
      sc_pair Q D D ∧ uc_process P e o M ∧
      (∀ H, sc_pair Q H H ↔ sc_pair P H H) ∧
      (∀ H J U V x y z, sc_pair P H J → sc_pair P U V →
        Chain H U x y → Chain U H x z → SameRow P y z) ∧ e ≠ o ∧ (∀ x, Origin Q x ↔ x=o) ∧
      rf_solution Q e K L ∧ Equivalent P (Links K) ∧
      (∀ x y, (∃ z, K x y z) ∧ ∃ z, L x y z) ∧
      Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) ∧
      uc_datum (Links K) ∧ uc_datum (Links L) ∧
      (∀ n m, fold_record K n (fold_record L m (uc_datum Q))) ∧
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
  obtain ⟨e,o,D,M,d,t,ne,org,sol,eq,total,q,s,first,second,_,chart⟩ :=
    mt_tower (uc_exact.mp h)
  have g := uc_equivalent.mpr t
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp sol))
  exact ⟨e,o,D,M,d,g,fun _ => uc_same_actions h.1 d g.1,
    fun _ _ _ _ _ _ _ a b c u => uc_pairs g b a c u,ne,org,sol,eq,total,q,s,
    uc_exact.mpr first,uc_exact.mpr second,
    fun n m => (fold n _).1.mpr ((fold m _).2.mpr h),chart⟩

/-- At any fixed finite depths, the universal and existential
membership tests retain their exact hypotheses. -/
theorem uc_membership (Q : X → X → Prop) (P : Prop) (n m : Nat) :
    ((∀ e K L, rf_solution Q e K L → fold_record K n (fold_record L m P)) ↔
      (uc_datum Q → P)) ∧
    ((∃ e K L, rf_solution Q e K L ∧ fold_record K n (fold_record L m P)) ↔
      uc_datum Q ∧ P) :=
  ⟨(scp_every Q P n m).trans (imp_congr uc_exact.symm Iff.rfl),
    (scp_some Q P n m).trans (and_congr uc_exact.symm Iff.rfl)⟩

#print axioms uc_tower
#print axioms uc_membership
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
