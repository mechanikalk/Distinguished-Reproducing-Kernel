import NativeProfileReturn
import NativeProfileFunction
import NativeProfileUniform
import NativeProfileOrientation
import NativeProfileMetric
import NativeProfileStar

/-! Consequences to be read back. The metric obstruction, the assembly
of streams and the assembly of functions remain explicit. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
variable {X Y Z : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {S : Z → Z → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y} {j k m : Z}
variable {t s : GaussianTerm}

open NativeIncidencePlane (Pairing)

theorem clean_iff (h : Three Q e f i) :
    (∀ x, ¬ Q x x) ↔ ¬ Obstruction Q e f i :=
  ⟨fun clean bad => (loop_iff_obstruction h).mpr bad |>.elim (fun x => clean x),
    fun good x loop => good ((loop_iff_obstruction h).mp ⟨x,loop⟩)⟩

theorem row_iff (h : Three Q e f i) :
    RowPoint.MetricLaws Q e f ↔ ¬ Obstruction Q e f i :=
  h.row_laws_iff.trans (clean_iff h)

theorem metric_iff (h : Three Q e f i) :
    MetricLaws Q e f ↔ ¬ Obstruction Q e f i ∧ StableEquality X :=
  h.metric_iff_clean_stable.trans (and_congr (clean_iff h) Iff.rfl)

structure ComparisonResults (Q : X → X → Prop) (e f i : X) (R : Y → Y → Prop)
    (a b c : Y) : Prop where
  existence : (∃ G, Compares Q e f i R a b c G) ↔ SameTable Q e f i R a b c
  exactRows : ∀ G, Compares Q e f i R a b c G → ∀ x p,
    Matches Q e f i x R a b c p ↔ ∃ q, G x q ∧ SameRow R q p
  agreement : ∀ G H, Compares Q e f i R a b c G → Compares Q e f i R a b c H →
    ∀ x p q, G x p → H x q → SameRow R p q
  arrivals : Covers Q e f i R a b c → (Arrivals Q e f i R a b c ↔ Covers R a b c Q e f i)
  streams : Covers Q e f i R a b c → Uniform Q e f i → SameTable Q e f i R a b c
  maps : StableEquality X → StableEquality Y →
    (MarkedComparison Q e f i R a b c ↔ SameTable Q e f i R a b c ∧
      ∃ u, Selects Q e f i R a b c u ∧ ∀ v, Selects Q e f i R a b c v → v=u)

theorem comparisons (h : Three Q e f i) (k : Three R a b c) :
    ComparisonResults Q e f i R a b c :=
  ⟨comparison_iff h k,fun _ g => g.exact h k,
    fun _ _ g d _ _ _ => g.agree d h k,fun d => d.arrivals_iff h k,
    fun d => d.upgrade h k,function_iff h k⟩

structure Results (Q : X → X → Prop) (e f i : X) : Prop where
  rule : Criterion Q e f i
  rule_preserved : Preserves Q e f i (fun _ => Criterion Q e f i)
  separate : ∀ x y, Radial Q e x → Radial Q e y → (SameTests Q e f i x Q e f i y ↔ x=y)
  rows : ∀ x y, Matches Q e f i x Q e f i y ↔ SameRow Q x y
  actions : ∃ d r : Relabel Q Q, (∀ x, d.send x=x) ∧ r.send e=e ∧ r.send f=f ∧
    Opposite Q e f i (r.send i) ∧ (∀ x y, Conjugate Q e f x y → r.send x=y) ∧
    d.send i≠r.send i ∧ ¬ SameRow Q (d.send i) (r.send i) ∧
    ∀ g : Relabel Q Q, g.send e=e → g.send f=f → Agreement e g d ∨ Agreement e g r
  paths : (∀ x, ¬ Q x x) ↔ ∀ u v z, PointReached Q e f i u → PointReached Q e f i v →
    PathSum Q e f u v z → ¬ Origin Q z
  finite : ∀ U V, PointRapid Q e f i U → PointRapid Q e f i V → FiniteCoverage Q e f i U V
  obstruction : (∃ x, Q x x) ↔ Obstruction Q e f i
  rowMetric : RowPoint.MetricLaws Q e f ↔ ¬ Obstruction Q e f i
  metric : MetricLaws Q e f ↔ ¬ Obstruction Q e f i ∧ StableEquality X
  lifts : WeakLifts Q e f i → RowPoint.MetricLaws Q e f ∧
    (MetricLaws Q e f ↔ StableEquality X) ∧ TripleDefinite Q e f ∧
    ∀ x z, Pairing Q e f x x z → (Origin Q z ↔ Origin Q x)
  others : ∀ (Y : Type) (R : Y → Y → Prop) a b c,
    Axis.ConditionalBook R a b c → ComparisonResults Q e f i R a b c

theorem results (h : Three Q e f i) : Results Q e f i :=
  ⟨criterion Q e f i,criterion_preserved Q e f i,
    fun _ _ => axis_tests h,fun _ _ => matches_iff_row h,two_actions h,
    no_loop_iff_path h,fun _ _ => finite_coverage h,loop_iff_obstruction h,row_iff h,metric_iff h,
    fun l => ⟨row_laws h l,metric_iff_stable h l,triple_definite h l,fun _ _ => anisotropy h l⟩,
    fun _ _ _ _ _ book => comparisons h (pressure_iff.mp (Axis.conditional_iff.mp book))⟩

#print axioms row_iff
#print axioms metric_iff
#print axioms comparisons
#print axioms results
end Concise.NativeIncidenceDiagram.LocalBook.Profile
