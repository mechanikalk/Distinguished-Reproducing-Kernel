import GapEntry

/- The sweep excludes self-incidence without a simultaneous family of
   scalar drawings. Compact quadrance and spread lie between zero and
   the unit in the order defined by incidence. -/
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
open NativeIncidenceDiagram (RowPoint Metric MetricLaws StableEquality)

def CompactMetric (Q : X → X → Prop) (e f : X) :=
  RowPoint.MetricLaws Q e f ∧ (MetricLaws Q e f ↔ StableEquality X) ∧
  TripleDefinite Q e f ∧ (∀ x, ¬ Q x x) ∧
  (∀ x z, Pairing Q e f x x z → (Origin Q z ↔ Origin Q x)) ∧
  ∀ o, Origin Q o → ∀ x y, ∃ q t, Metric Q e f true x y q t ∧ Plus Q e f q t e ∧
    NormTest Q e o q ∧ NormTest Q e q e ∧ NormTest Q e o t ∧ NormTest Q e t e ∧
    (NormLess Q e o q ↔ ¬ SameRow Q x y) ∧ (NormLess Q e o t ↔ ¬ Q x y)

theorem sweep_metric (h : Three Q e f i) (sw : Sweep Q e) : CompactMetric Q e f := by
  have panel := panel_of_three h
  have mobile : Mobile Q e f i :=
    mobile_iff.mpr ⟨geometric_iff.mpr panel,(sweep_iff panel).mp sw⟩
  have clean := Direction.clean panel (sw.rays (normalized_unit panel))
  have rows := h.row_laws_iff.mpr clean
  have stable := h.metric_iff_rows_stable.trans
    (show RowPoint.MetricLaws Q e f ∧ StableEquality X ↔ StableEquality X from
      ⟨And.right,fun s => ⟨rows,s⟩⟩)
  refine ⟨rows,stable,h.no_loop_iff_triple.mp clean,clean,
    fun _ _ => h.definite_of_no_loop clean,?_⟩
  intro o ho x y
  have p := spine_of_panel panel ho mobile.homogeneous
  have anc := anchor_of_panel panel
  obtain ⟨q,t,lab⟩ := Flow.available panel clean x y
  have value := (panel.metric_iff true x y q t).mp lab
  obtain ⟨sq,st,tq⟩ := norm_compact p anc (fun {_ _ _} => h.drawing_comm) lab
  have qt := panel.moves.commute ho tq
  have lower {a : X} (sa : SquareValue Q e f a) : NormTest Q e o a := by
    have ra := (norm_square_fixed p sa).1
    exact (norm_test p anc o a).mpr
      ⟨a,sa,panel.moves.commute ho (panel.moves.plus_zero ra ho)⟩
  have strict {a : X} {P : Prop} (sa : SquareValue Q e f a) (z : Origin Q a ↔ P) :
      NormLess Q e o a ↔ ¬ P :=
    ⟨fun l v => l.2 (p.pin (z.mpr v)).symm,
      fun n => ⟨lower sa,fun eq => n (z.mp (eq ▸ ho))⟩⟩
  exact ⟨q,t,value,qt,lower sq,(norm_test p anc q e).mpr ⟨t,st,qt⟩,
    lower st,(norm_test p anc t e).mpr ⟨q,sq,tq⟩,
    strict sq (h.quadrance_row clean ⟨t,value⟩),strict st (h.incident x y t ⟨q,value⟩)⟩

theorem realized_sweep (w : WholeComparison K) (g : RealizesKernel Q e f i K) :
    Sweep Q e := by
  obtain ⟨_,_,_,r⟩ := comparison_one.mp w
  exact trials_unmarked_sweep g.1 (realizes_links g) r.1.2.1 r.1.2.2.1 r.1.2.2.2.1

theorem realized_metric (w : WholeComparison K) (g : RealizesKernel Q e f i K) :
    CompactMetric Q e f :=
  sweep_metric g.1 (realized_sweep w g)

/-- Actual bijections carrying each point to the axis separate points. -/
theorem directions_metric (h : Three Q e f i) (d : Directions Q e) :
    CompactMetric Q e f ∧ StableEquality X ∧ MetricLaws Q e f := by
  have s := (directed_iff.mpr ⟨panel_of_three h,d⟩).stable
  have m := sweep_metric h (relabel_sweep d)
  exact ⟨m,s,m.2.1.mpr s⟩

/-- It suffices to isolate one fibre of each chosen correspondence.
    No entire function selecting images is required. -/
theorem metric_iff_unique_preimages (w : WholeComparison K) (g : RealizesKernel Q e f i K) :
    MetricLaws Q e f ↔ ∀ x, ∃ S y, Transport K S ∧ S x y ∧ Radial Q e y ∧
      ∀ z, S z y → x=z := by
  have sw := realized_sweep w g
  have panel := panel_of_three g.1
  have mobile : Mobile Q e f i :=
    mobile_iff.mpr ⟨geometric_iff.mpr panel,(sweep_iff panel).mp sw⟩
  apply (sweep_metric g.1 sw).2.1.trans
  constructor
  · intro stable x
    have eq : Agree K (Dual Q e true) :=
      fun u v a => (g.2 u v a).trans (panel.dual_iff true u v a).symm
    obtain ⟨S,y,d,xy,ry,pre⟩ := (along_of_mobile mobile true eq).2 x
    exact ⟨S,y,d,xy,ry,fun z h => stable x z (pre z h)⟩
  intro moves x z nn
  obtain ⟨S,y,d,xy,ry,pre⟩ := moves x
  obtain ⟨o,ho⟩ := panel.incidence.origin
  have p := spine_of_panel panel ho mobile.homogeneous
  have b := g.correspondence d.1 d.2.1 d.2.2
  obtain ⟨u,zu⟩ := d.1 z
  have row : SameRow Q u y := by
    intro v
    obtain ⟨k,kv⟩ := b.right v
    exact (b.edge zu kv).symm.trans ((((g.1.row_equivalence x z).mpr nn) k).symm.trans
      (b.edge xy kv))
  exact pre z (p.axis ry row ▸ zu)

#print axioms CompactMetric
#print axioms sweep_metric
#print axioms realized_sweep
#print axioms realized_metric
#print axioms directions_metric
#print axioms metric_iff_unique_preimages
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
