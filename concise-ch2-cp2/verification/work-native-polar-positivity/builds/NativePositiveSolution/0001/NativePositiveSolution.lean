import NativePositiveDecision
import NativePositiveInfiniteControl
import NativePositiveFiniteBounds
import NativePositiveCanonical
import NativePositiveTriple

/-! The countable interpretation recovers its finite justifications. The
existence and comparison of marked carriers are separate model results. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeIncidencePlane (Plus)
variable {X Y : Type} {Q : X → X → Prop} {e f i : X} {R : Y → Y → Prop} {a b c : Y}

theorem feedback :
    InfiniteEquation (unionMeaning Q e f i) ↔
    Pressure Q e f i ∧ (∀ j, unionMeaning Q e f i j) ∧
    (∀ n, (levels Q e f i n).assertion Q e f i) ∧
    (∀ a, Forced Q e f a ↔ Provable a) ∧ RuleLaws (Forced Q e f) ∧
    SignedMetricLaws Q e f ∧
    (RowPoint.MetricLaws Q e f ↔ TripleDefinite Q e f) ∧
    (MetricLaws Q e f ↔ TripleDefinite Q e f ∧ StableEquality X) ∧
    (∀ x, DrawnPoint Q e f i x → ¬ Q x x) ∧
    (∀ x y : RowPoint Q e, RowPoint.FiniteDrawing f i x → RowPoint.FiniteDrawing f i y →
      ∀ q t, RowPoint.Value f true x y q t →
      NonnegRatio Q e f q ∧ NonnegRatio Q e f t ∧ Plus Q e f q t e ∧
      (PositiveRatio Q e f q ↔ x ≠ y) ∧ (PositiveRatio Q e f t ↔ ¬ RowPoint.Edge f x y)) := by
  refine ⟨fun u => ?_,fun g => geometric_fixed_iff.mpr g.1⟩
  have h := u.geometry
  exact ⟨geometric_fixed_iff.mp u,union_complete.mpr h,
    fun n => (adequate Q e f i n).justified h,h.forced_iff,h.forced_rules,h.mixed_metric,
    h.row_laws_iff.trans h.no_loop_iff_triple,
    h.metric_iff_clean_stable.trans (and_congr h.no_loop_iff_triple Iff.rfl),
    fun _ => h.drawn_no_loop,fun _ _ hx hy _ _ => h.finite_row_bounds hx hy⟩

theorem solution_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e f i : X), InfiniteEquation (unionMeaning Q e f i) := by
  obtain ⟨X,Q,e,f,i,h⟩ := witness
  exact ⟨X,Q,e,f,i,solution_projects.mpr h⟩

theorem solution_isomorphism (u : InfiniteEquation (unionMeaning Q e f i))
    (v : InfiniteEquation (unionMeaning R a b c)) :
    ∃ g : Relabel Q R, g.send e=a ∧ g.send f=b ∧ g.send i=c ∧
      ∀ k : Relabel Q R, k.send e=a → k.send f=b → k.send i=c → k.send=g.send :=
  marked_unique (solution_projects.mp u) (solution_projects.mp v)

#print axioms feedback
#print axioms solution_exists
#print axioms solution_isomorphism
end Concise.NativeIncidenceDiagram.LocalBook
