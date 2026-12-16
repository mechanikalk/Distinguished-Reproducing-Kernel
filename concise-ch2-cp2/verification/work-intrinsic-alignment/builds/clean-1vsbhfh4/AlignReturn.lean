import AlignRaw

/- The unmarked whole return excludes a pole, before any analytic
   closure is used. On closed tables this also suffices for return. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)

variable {T : Y → Y → Y → Prop}

theorem whole_no_pole (w : WholeComparison K) : ¬ Pole K := by
  obtain ⟨_,_,_,r⟩ := comparison_one.mp w
  have d := (links_tests r.datum).1.geometry
  rintro ⟨_,u,_,hit⟩
  exact Polar.clean d.spine d.anchor u (.inl hit)

theorem closed_compact (d : Flow.ClosedTable K) (clear : ¬ Pole K) :
    ∃ e f i, Basis.Full (TableEdges K) e f i ∧ RealizesKernel (TableEdges K) e f i K := by
  obtain ⟨e,f,i,s,r,tag,g⟩ := d.output
  have eq : s=true := by
    cases s
    · exact (clear (tag.mpr rfl)).elim
    · exact rfl
  subst s
  have h := r.1.inputs
  exact ⟨e,f,i,Basis.full_iff.mpr r,h,fun x y z =>
    (g x y z).trans ((panel_of_three h).dual_iff true x y z)⟩

theorem whole_of_full (a : Basis.Full Q e f i) (g : RealizesKernel Q e f i K) :
    WholeComparison K := by
  obtain ⟨o,ho⟩ := g.1.ground.2.reflection.origin
  exact comparison_one.mpr ⟨e,f,o,(realized_iff g).mpr ⟨ho,full_sweep a⟩⟩

theorem closed_whole_iff (d : Flow.ClosedTable K) : WholeComparison K ↔ ¬ Pole K := by
  refine ⟨whole_no_pole,?_⟩
  intro clear
  obtain ⟨_,_,_,a,g⟩ := closed_compact d clear
  exact whole_of_full a g

theorem closed_whole_realized :
    Flow.ClosedTable K ∧ WholeComparison K ↔
      ∃ Q e f i, RealizesKernel Q e f i K ∧ Flow.TableLimits Q e f i := by
  constructor
  · rintro ⟨d,w⟩
    obtain ⟨_,_,_,a,g⟩ := closed_compact d (whole_no_pole w)
    exact ⟨_,_,_,_,g,a.limits⟩
  rintro ⟨Q,e,f,i,g,limits⟩
  have ready : Flow.Ready Q e f i := ⟨initial_rows.mpr g.1,limits⟩
  exact ⟨Flow.close_of_dual ready true (fun x y z =>
    (g.2 x y z).trans ((panel_of_three g.1).dual_iff true x y z).symm),
    whole_of_full (Basis.full_iff.mpr ready) g⟩

theorem compact_unique (a : Flow.ClosedTable K) (w : WholeComparison K)
    (b : Flow.ClosedTable T) (v : WholeComparison T) :
    ∃ G : X → Y → Prop, (∀ x, ∃ p, G x p) ∧ (∀ p, ∃ x, G x p) ∧
      ∀ x y z p q t, G x p → G y q → G z t → (K x y z ↔ T p q t) :=
  (closed_tables_iff a b).mpr
    ⟨fun p => (whole_no_pole w p).elim,fun p => (whole_no_pole v p).elim⟩

theorem closed_pair (d : Flow.ClosedTable K) :
    ∃ e f i, let Q := TableEdges K
      Basis.Full Q e f i ∧
      (∀ s, Flow.ClosedTable (Dual Q e s) ∧ (WholeComparison (Dual Q e s) ↔ s=true)) ∧
      ∃ s, Agree K (Dual Q e s) := by
  obtain ⟨e,f,i,b,r,_,tab⟩ := d.output
  have a := Basis.full_iff.mpr r
  refine ⟨e,f,i,a,?_,b,tab⟩
  intro s
  have c := Flow.close_of_dual (K:=Dual (TableEdges K) e s) r s (fun _ _ _ => Iff.rfl)
  refine ⟨c,?_⟩
  cases s
  · exact ⟨fun w => (whole_no_pole w (panel_of_three r.1.inputs).reciprocal_pole).elim,
      fun eq => Bool.noConfusion eq⟩
  exact ⟨fun _ => rfl,fun _ => (full_kernel a).1⟩

#print axioms whole_no_pole
#print axioms closed_compact
#print axioms whole_of_full
#print axioms closed_whole_iff
#print axioms closed_whole_realized
#print axioms compact_unique
#print axioms closed_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
