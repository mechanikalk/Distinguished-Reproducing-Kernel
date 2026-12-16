import CrossClosure
import CrossMetric

/-! The input of the compact test is the unlabelled ternary table.
The edges in the conclusion are obtained from that same table. -/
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
variable {B : X → X → X} {d g k s : X}

theorem cross_compact_iff :
    Flow.ClosedTable K ∧ WholeComparison K ↔
      ∃ e f i, Basis.Full (Links K) e f i ∧ Agree K (CrossDual (Links K) e f true) := by
  constructor
  · rintro ⟨d,w⟩
    obtain ⟨_,_,_,a,g⟩ := closed_compact d (whole_no_pole w)
    have r := (Basis.full_iff.mp a).transfer (realizes_links g)
    exact ⟨_,_,_,Basis.full_iff.mpr r,cross_reproduction w g⟩
  rintro ⟨_,_,_,a,g⟩
  have h := a.intrinsic.inputs
  exact closed_whole_realized.mpr ⟨_,_,_,_,⟨h,fun x y z =>
    (g x y z).trans ((cross_dual_iff h (full_sweep a)).trans
      ((panel_of_three h).dual_iff true x y z))⟩,a.limits⟩

theorem cross_return (r : ReturnsAt K e f o) (twin : TwinRepresentative (Links K) e f)
    (grid : Restore (meaning (Links K) e f i) 1) :
    let P := Links K
    (∀ x y, ∃ z, CrossAt P x y z ∧ ∀ u, CrossAt P x y u → SameRow P u z) ∧
    (∀ a, ∃ x, CrossValue P e f i a x ∧ ∀ y, CrossValue P e f i a y → y=x) ∧
    Agree K (CrossDual P e f true) ∧
    ((∃ V : Seed.Expr → X, ∀ a, CrossValue P e f i a (V a)) →
      Flow.ClosedTable K ∧ WholeComparison K) := by
  intro P
  have h := ((restore_grid_source_iff r.source twin).mp grid).geometry
  have sw := r.spine.sweep
  have g := (realization_iff_three r).mpr h
  have w : WholeComparison K := comparison_one.mpr ⟨_,_,_,r⟩
  refine ⟨?_,?_,cross_reproduction w g,?_⟩
  · intro x y
    obtain ⟨z,c⟩ := cross_exists h sw x y
    exact ⟨z,c,fun _ k => pointwise_crossing_unique h sw k c⟩
  · intro a
    obtain ⟨x,_,v,u⟩ := cross_value_unique h sw a
    exact ⟨x,v,u⟩
  intro eval
  have a := cofinal_full h (Flow.uniform_sample h ((cross_interpreter_iff h sw).mp eval))
  exact closed_whole_realized.mpr ⟨_,_,_,_,g,a.limits⟩

theorem cross_rigidity (a : Basis.Full Q e f i) (b : Basis.Full R l m j') :
    let G := EndpointGrid Q e f i R l m j'
    Profile.Compares Q e f i R l m j' G ∧
      ∀ x y p q, G x p → G y q → ∀ sign,
        (CrossDomain Q e f sign x y ↔ CrossDomain R l m sign p q) ∧
        ∀ z t, G z t →
          (CrossDual Q e f sign x y z ↔ CrossDual R l m sign p q t) ∧
          (CrossQuadrance Q e f sign x y z ↔ CrossQuadrance R l m sign p q t) ∧
          (CrossSpread Q e f sign x y z ↔ CrossSpread R l m sign p q t) := by
  obtain ⟨g,_,obs⟩ := full_rigidity a b
  have h := a.intrinsic.inputs
  have k := b.intrinsic.inputs
  have u := full_sweep a
  have v := full_sweep b
  refine ⟨g,fun _ _ _ _ xp yq s => ?_⟩
  obtain ⟨dom,d⟩ := obs _ _ _ _ xp yq s
  refine ⟨(cross_domain_iff h u).trans (dom.trans (cross_domain_iff k v).symm),?_⟩
  intro z t zt
  obtain ⟨sign,quad,spr⟩ := d _ _ zt
  exact ⟨(cross_dual_iff h u).trans (sign.trans (cross_dual_iff k v).symm),
    (cross_quadrance_iff h u).trans (quad.trans (cross_quadrance_iff k v).symm),
    (cross_spread_iff h u).trans (spr.trans (cross_spread_iff k v).symm)⟩

#print axioms cross_compact_iff
#print axioms cross_return
#print axioms cross_rigidity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
