import ReturnPhaseLabCycle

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

/-- A root of minus one is nonreal already on the pre-test chart.
Otherwise it would represent minus one as a squared norm. -/
theorem phl_nonreal (p : Spine Q e f o) (neg : Plus Q e f e a o)
    (sq : Times Q e f i i a) (ij : Adjoint Q e f i j) : i ≠ j := by
  intro h
  subst j
  exact norm_sum_live p (unit_square p) ⟨_,_,ij,sq⟩ p.unit neg p.origin

/-- On every separated chart of the base and for any root of minus
one, a single cyclic reading replaces all simultaneous product tests. -/
theorem phl_test (g : uc_base Q e o G) (d : Bridge Q R F)
    (de : F e E) (dz : F o O) (sep : ∀ a b, SameRow R a b → a=b)
    (p : Spine R E I O) (anc : Anchor R E) {n r : Y}
    (neg : Plus R E I E n O) (sq : Times R E I r r n) :
    rs_test Q ↔ phl_cycle R E I r := by
  obtain ⟨_,ij⟩ := adjoint_exists p (product_axes sq).1
  exact (uc_chart_iff g d de dz sep p anc).trans
    (phl_iff p ij (phl_nonreal p neg sq ij)).symm

/-- The recurring base itself produces the chart and a nonreal root.
No product test is used to construct them. On this very chart, the
cyclic reading of that one root is equivalent to the full datum.
On success, the same root is a skew unit and gives both kernel faces. -/
theorem phl_chart (h : rdr_base Q e o M ∧ rg_recur Q M) :
    ∃ (D N : X → X → Prop) (Y : Type) (R : Y → Y → Prop) (F : X → Y → Prop)
      (E I O n r s : Y),
      sc_pair Q D D ∧ uc_base (ProbeHit Q D) e o N ∧
      Bridge (ProbeHit Q D) R F ∧ (∀ a b, SameRow R a b → a=b) ∧ F e E ∧ F o O ∧
      Spine R E I O ∧ Anchor R E ∧ Plus R E I E n O ∧ Times R E I r r n ∧
      Adjoint R E I r s ∧ r ≠ s ∧
      (rdr_datum Q ↔ phl_cycle R E I r) ∧
      (phl_cycle R E I r → AxialPhase R E I O r) ∧
      (∀ K L, rf_solution Q e K L ↔
        phl_cycle R E I r ∧ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false)) := by
  have frame := rdr_marked.mp h
  obtain ⟨sym,D,N,t,g⟩ := cf_marked.mp ⟨M,oc_forward frame⟩
  obtain ⟨Y,R,F,E,I,O,d,sep,_,de,dz,p,anc⟩ := uc_plane g
  obtain ⟨n,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin
    (show Radial R E E from .inl rfl) (zero_axis p.origin)
  obtain ⟨r,sq⟩ := uc_roots g d de dz sep p
    ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
  obtain ⟨s,ij⟩ := adjoint_exists p (product_axes sq).1
  have ne := phl_nonreal p neg sq ij
  have edge : uc_process (ProbeHit Q D) e o N ↔ rs_test (ProbeHit Q D) :=
    ⟨fun k => (uc_edges.mp k).2, fun k => uc_edges.mpr ⟨g,k⟩⟩
  have link := (rdr_products frame).trans ((oc_products frame).trans
    ((uc_before sym t g).trans (edge.trans (phl_test g d de dz sep p anc neg sq))))
  refine ⟨D,N,Y,R,F,E,I,O,n,r,s,t,g,d,sep,de,dz,p,anc,neg,sq,ij,ne,
    ⟨fun k => link.mp k.1,fun cy => ⟨link.mpr cy,e,o,M,h⟩⟩,?_,?_⟩
  · exact fun cy => sy_skew p ((phl_iff p ij ne).mp cy) neg sq
  intro K L
  apply rdr_equation.trans
  exact and_congr ⟨fun k => link.mp k.1,fun cy => ⟨link.mpr cy,o,M,h⟩⟩ Iff.rfl

#print axioms phl_nonreal
#print axioms phl_test
#print axioms phl_chart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
