import ReturnFrameChoice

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

/-- Recovery for every tested frame. Its actual marks are used in
the cubic equations, the separated chart and the history of growth. -/
theorem cf_fixed (h : cf_frame Q e o M)
    (test : ∀ H J, sc_pair Q H H → sc_pair Q J J → co_overlap Q H J) :
    ∃ D N,
      let P := ProbeHit Q D
      sc_pair Q D D ∧ uc_process P e o N ∧
      (((∀ x, ¬ Q x x) ∧ D=Eq ∧ N=M) ∨
       (Q e e ∧ D=po_neg Q o ∧ N=Chain (po_neg Q o) M)) ∧
      (∀ x y z, N x y → IntrinsicSum Q e x z → SameRow Q y z) ∧
      (∀ x n, ∃ i y t, (i=n+1 ∨ i=n+2) ∧ gr_path N x i y ∧ Radial P e t ∧ P y t ∧
        (∀ z, gr_past P N x n z → ¬ P z t) ∧
        ∀ j z, gr_path N x j z → (P z t ↔ j=i)) ∧
      let K := Dual Q e true
      let L := Dual Q e false
      e ≠ o ∧ (∀ x, Origin Q x ↔ x=o) ∧
      rf_solution Q e K L ∧ Equivalent P (Links K) ∧
      (∀ x y, (∃ z, K x y z) ∧ ∃ z, L x y z) ∧
      Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) ∧
      cf_datum (Links K) ∧ cf_datum (Links L) ∧
      (∀ n m, fold_record K n (fold_record L m (cf_datum Q))) ∧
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
  obtain ⟨D,N,d,proc,side,add⟩ := cf_normalize h test
  have p := uc_equivalent.mp proc
  have g := mt_equivalent.mp p
  have t : co_test Q e o D N := ⟨h.1,d,g⟩
  have sol := co_respond t
  obtain ⟨eq,zero,total,q,s⟩ := lm_output (er_marked.mp ⟨N,co_marked.mp t⟩) sol
  have back {R : X → X → Prop} {L : X → X → X → Prop}
      (v : rf_solution R e (Dual Q e true) L) : cf_datum R := by
    obtain ⟨a,b,A,f⟩ := (cf_equation.mp v).1
    exact ⟨a,e,b,A,f⟩
  obtain ⟨first,second,_⟩ := rf_again sol
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp sol))
  refine ⟨D,N,d,proc,side,add,fun x => (mt_history p x).2,co_ne g,zero,sol,eq,total,q,s,
    back first,back second,?_,?_⟩
  · intro n m
    exact (fold n _).1.mpr ((fold m _).2.mpr ⟨test,e,o,M,h⟩)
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

theorem cf_tower (h : cf_datum Q) :
    ∃ e o M D N,
      let P := ProbeHit Q D
      cf_frame Q e o M ∧ sc_pair Q D D ∧ uc_process P e o N ∧
      (∀ x y z, N x y → IntrinsicSum Q e x z → SameRow Q y z) ∧
      let K := Dual Q e true
      let L := Dual Q e false
      e ≠ o ∧ (∀ x, Origin Q x ↔ x=o) ∧
      rf_solution Q e K L ∧ Equivalent P (Links K) ∧
      (∀ x y, (∃ z, K x y z) ∧ ∃ z, L x y z) ∧
      Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) ∧
      cf_datum (Links K) ∧ cf_datum (Links L) ∧
      (∀ n m, fold_record K n (fold_record L m (cf_datum Q))) ∧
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
  obtain ⟨test,e,o,M,f⟩ := h
  obtain ⟨D,N,d,g,_,add,_,all⟩ := cf_fixed f test
  exact ⟨e,o,M,D,N,f,d,g,add,all⟩

#print axioms cf_fixed
#print axioms cf_tower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
