import NativeFlowReturn

/-! The supported report records implications under their actual
hypotheses. It does not grant an interpreter or completeness for
relation-valued streams merely by including them as propositions. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Flow
open Projective (quadrance spread)

structure FlowReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : SeedReport Q e f i
  rows : InitialRows Q e f i
  sites : ∀ x, Flow.Site Q e i x ↔ Drawn Q e f i x
  limits : Flow.TableLimits Q e f i ↔ Flow.GraphClosed Q e i
  coordinates : Flow.GraphClosed Q e i ↔ Flow.Continuity Q e f i
  evaluation : Interpreter Q e i → Flow.TableLimits Q e f i ∧ Flow.Sample Q e f i
  sampled : Flow.Sample Q e f i → ReachedStep Q e f i
  closed : Flow.TableLimits Q e f i → ReachedStep Q e f i
  complete : ReachedStep Q e f i → TripleDefinite Q e f ∧ (∀ x, ¬ Q x x) ∧
    Projective.CompleteReadings Q e ∧ Flow.Repeatable Q e
  motion : ∀ K, RealizesKernel Q e f i K → ReachedStep Q e f i →
    AllOrbits K ∧ MatchingSamples K ∧ MarkedOrbits K ∧
    ∀ x y, (∃ S, TableAction K S ∧ S x y) ↔ Matched K x y
  measurements : ∀ A, Flow.Channel Q e A → ReachedStep Q e f i →
    Flow.Decodes Q e A ∧ Flow.Fragment A e f i ∧ Flow.Arithmetic Q e A ∧
    Recovery (Flow.Contact A) e f ∧ InitialRows (Flow.Contact A) e f i ∧
    (Flow.TableLimits Q e f i ↔ Flow.TableLimits (Flow.Contact A) e f i) ∧
    Filled (Flow.Rebuild A) ∧ ∀ x y q t, Fill (Flow.Rebuild A) x y q t ↔ Flow.Rebuild A x y q t
  tag : ∀ A, Flow.Channel Q e A → ReachedStep Q e f i →
    (Flow.IsQuadrance A ↔ Agree A (quadrance Q e true)) ∧
    (¬ Flow.IsQuadrance A ↔ Agree A (spread Q e true))
  return_table : ∀ A, Flow.Channel Q e A → Flow.TableLimits Q e f i →
    Flow.Ready (Flow.Contact A) e f i ∧ (∀ b, Flow.Ready (TableEdges (Flow.Signed A b)) e f i) ∧
    AllOrbits (Flow.Signed A true) ∧ TripleDefinite (Flow.Contact A) e f

theorem flow_report (h : Three Q e f i) : FlowReport Q e f i := by
  have rows := initial_rows.mpr h
  refine ⟨seed_report h,rows,Flow.site_drawn h,Flow.table_iff h,Flow.graph_iff h,?_,sample_reached h,
    fun l => Flow.Ready.reached ⟨rows,l⟩,?_,fun _ g => Flow.motions g,
    fun _ a r => Flow.read_back h r a,fun _ a r => (channel_recovery h r a).2.2,?_⟩
  · intro g
    have u := (uniform_iff_interpreter h).mpr g
    exact ⟨(Flow.table_iff h).mpr ((Flow.graph_iff h).mpr (uniform_continuity h u)),uniform_sample h u⟩
  · intro r
    have clean := reached_no_loop h r
    exact ⟨reached_definite h r,clean,(Projective.complete_iff h).mpr clean,repeatable h r⟩
  · intro A a l
    obtain ⟨_,next,_,_,_,t⟩ := one_table ⟨rows,l⟩ a
    exact ⟨next,t⟩

#print axioms flow_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
