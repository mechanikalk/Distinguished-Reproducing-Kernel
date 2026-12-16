import ReturnCoThermal

/-! Follow the input through both faces and the separated chart.
The column action may change the polarity of the incidence. -/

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
open NativeIncidencePlane (Inverse)
variable {D M : X → X → Prop}

theorem co_original_faces (h : co_test Q e o D M) (s : Bool) :
    Agree (Dual Q e s) (Dual (ProbeHit Q D) e s) := by
  have sol := co_respond h
  have eq := (lm_output (er_marked.mp ⟨M,co_marked.mp h⟩) sol).1
  have same := (co_equation.mp (rf_again sol).1).2
  intro x y z
  cases s
  · exact (same.2 x y z).trans ((eq.dual e false x y z).symm)
  · exact (same.1 x y z).trans ((eq.dual e true x y z).symm)

/-- The chart, the marks, the origin, the table and the thermal response
are outputs. The separated carrier is connected to the original by G. -/
theorem co_tower (h : co_datum Q) :
    ∃ e o D M,
      let P := ProbeHit Q D
      let K := Dual Q e true
      let L := Dual Q e false
      co_test Q e o D M ∧ e ≠ o ∧ (∀ x, Origin Q x ↔ x=o) ∧
      rf_solution Q e K L ∧ Equivalent P (Links K) ∧
      (∀ x y, (∃ z, K x y z) ∧ ∃ z, L x y z) ∧
      Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) ∧
      co_datum (Links K) ∧ co_datum (Links L) ∧
      (∀ n m, fold_record K n (fold_record L m (co_datum Q))) ∧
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
  obtain ⟨e,o,D,M,t⟩ := h
  have g := t.2.2
  have sol := co_respond t
  obtain ⟨eq,zero,total,q,s⟩ := lm_output (er_marked.mp ⟨M,co_marked.mp t⟩) sol
  obtain ⟨first,second,_⟩ := rf_again sol
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp sol))
  refine ⟨e,o,D,M,t,co_ne g,zero,sol,eq,total,q,s,
    ⟨e,co_invert first⟩,⟨e,co_invert second⟩,?_,?_⟩
  · intro n m
    exact (fold n _).1.mpr ((fold m _).2.mpr ⟨e,o,D,M,t⟩)
  have base := co_return g
  obtain ⟨Y,R,G,E,F,O,st,d,de,dz,sep,carry,pair,chart,logic,cl,heat,_⟩ :=
    rs_solution (rs_marked.mpr base)
  have r := (sx_dual st).1
  have p := r.spine
  have axis : DistinctAxis R E := fun _ row => sep _ _ row
  have ops := ir_carry_operations (ir_iff.mp base).1 axis d de
  obtain ⟨a,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin (.inl rfl) (zero_axis p.origin)
  have proc := (co_closure r).mpr (cl_exact.mp cl).2
  have phase := co_phase r neg ((co_balance r neg).mp proc).1
  refine ⟨Y,R,G,E,F,O,d,de,dz,sep,?_,ops,st,pair,r,r.source,chart,logic,cl.1,
    dg_uniform_iff r,fun _ => co_roots g d de dz sep st.1.spine,
    fun _ => st.1.spine.two_sided_inverse,phase,heat⟩
  intro sign x y z u v w dx dy dw
  exact (co_original_faces t sign x y z).trans (carry sign dx dy dw)

#print axioms co_original_faces
#print axioms co_tower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
