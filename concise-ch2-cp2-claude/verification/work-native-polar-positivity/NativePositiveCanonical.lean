import NativePositiveRows

/-! Comparing equality of names and equality of arbitrary representatives.
The first two comparisons hold purely by diagrams. The last statements
instantiate them with the earlier sequence proof of irreflexivity. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram.LocalBook.Three
variable {X : Type} {Q : X → X → Prop} {e f i : X}
variable (h : Three Q e f i)
include h

theorem row_laws_iff_total :
    RowPoint.MetricLaws Q e f ↔ ∀ x y, MetricDomain Q e f true x y :=
  h.row_laws_iff.trans h.no_loop_iff_compact

theorem metric_iff_rows_stable : MetricLaws Q e f ↔ RowPoint.MetricLaws Q e f ∧ StableEquality X := by
  apply h.metric_iff_clean_stable.trans
  exact ⟨fun ⟨clean,s⟩ => ⟨h.row_laws_iff.mpr clean,s⟩,
    fun ⟨g,s⟩ => ⟨h.row_laws_iff.mp g,s⟩⟩

theorem row_laws : RowPoint.MetricLaws Q e f :=
  h.row_laws_iff.mpr h.irreflexive

theorem metric_iff_stable : MetricLaws Q e f ↔ StableEquality X :=
  ⟨h.stable_of_metric,fun stable => h.metric_iff_rows_stable.mpr ⟨h.row_laws,stable⟩⟩

#print axioms row_laws_iff_total
#print axioms metric_iff_rows_stable
#print axioms row_laws
#print axioms metric_iff_stable
end Concise.NativeIncidenceDiagram.LocalBook.Three
