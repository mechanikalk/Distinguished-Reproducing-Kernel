import ReturnMeetDatum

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
theorem mt_tower (h : mt_datum Q) :
    ∃ e o D M,
      let P := ProbeHit Q D
      let K := Dual Q e true
      let L := Dual Q e false
      sc_pair Q D D ∧ mt_process P e o M ∧ e ≠ o ∧ (∀ x, Origin Q x ↔ x=o) ∧
      rf_solution Q e K L ∧ Equivalent P (Links K) ∧
      (∀ x y, (∃ z, K x y z) ∧ ∃ z, L x y z) ∧
      Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) ∧
      mt_datum (Links K) ∧ mt_datum (Links L) ∧
      (∀ n m, fold_record K n (fold_record L m (mt_datum Q))) ∧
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
  obtain ⟨e,o,D,M,t,ne,org,sol,eq,total,q,s,first,second,_,chart⟩ :=
    co_tower (mt_exact.mp h)
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp sol))
  exact ⟨e,o,D,M,t.2.1,mt_equivalent.mpr t.2.2,ne,org,sol,eq,total,q,s,
    mt_exact.mpr first,mt_exact.mpr second,
    fun n m => (fold n _).1.mpr ((fold m _).2.mpr h),chart⟩

/-- Each of the two recovered tables also records the reduced input
and the reduction rules. Every premise of these rules remains visible. -/
theorem mt_record {L : X → X → X → Prop} (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m (
      mt_datum Q ∧ mt_datum (Links K) ∧ mt_datum (Links L) ∧
      (∃ o D M, sc_pair Q D D ∧ mt_process (ProbeHit Q D) e o M ∧
        ∀ x y, Radial (ProbeHit Q D) x o ∧ Radial (ProbeHit Q D) y o) ∧
      (∀ (Y : Type) (R : Y → Y → Prop), mt_datum R ↔
        ∃ E A, rf_solution R E A (cs_face_other A)) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (E O : Y) (T : Y → Y → Prop),
        mt_process R E O T ↔ co_process R E O T) ∧
      ∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp h))
  apply (fold n _).1.mpr
  apply (fold m _).2.mpr
  obtain ⟨o,D,M,sy,d,p⟩ := (mt_equation.mp h).1
  obtain ⟨k,l,_⟩ := rf_again h
  have meet := mt_intersection p.1 p.2.1 (p.2.2.1 e (.inl rfl)) p.2.2.2.1
  exact ⟨⟨sy,e,o,D,M,d,p⟩,mt_exact.mpr ⟨e,co_invert k⟩,mt_exact.mpr ⟨e,co_invert l⟩,
    ⟨o,D,M,d,p,meet.2⟩,fun _ _ => mt_solution,fun _ _ _ _ _ => mt_equivalent,fold⟩

#print axioms mt_tower
#print axioms mt_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
