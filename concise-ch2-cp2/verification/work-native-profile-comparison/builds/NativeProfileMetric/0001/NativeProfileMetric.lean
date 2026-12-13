import NativeProfileBoundFinite
import NativeProfileBoundRapid
import NativeProfilePath

/-! Every finite segment has a coherent inverse drawing. A loop
would produce a reached pair for which the denominator vanishes,
so no pair of approximating sequences can have a synchronized
rapid drawing. For the converse metric implication it suffices
that failure of such a drawing be impossible for each reached pair. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Pairing)
variable {X : Type} {Q : X → X → Prop} {e f i x z : X}

/-- Each requested length has its own witnesses. Extension preserves
all eight sample values, and any two drawings agree on their overlap. -/
def FiniteCoverage (Q : X → X → Prop) (e f i : X) (U V : Nat → X) :=
  (∀ n, ∃ s, FiniteLift Q e f i U V n s) ∧
  (∀ m n s, FiniteLift Q e f i U V m s → m ≤ n →
    ∃ t, FiniteLift Q e f i U V n t ∧ ∀ k, k < m → t k=s k) ∧
  ∀ m n s t, FiniteLift Q e f i U V m s → FiniteLift Q e f i U V n t →
    ∀ k, k < m → k < n → s k=t k

/-- A specific zero of the path sum, with all its finite lifts.
The last clause rules out synchronized rapid lifts for any inputs
approximating these limits. -/
def Obstruction (Q : X → X → Prop) (e f i : X) :=
  ∃ u v z, PointReached Q e f i u ∧ PointReached Q e f i v ∧
    PathSum Q e f u v z ∧ Origin Q z ∧
    (∀ U V, PointRapidTo Q e f i U u → PointRapidTo Q e f i V v →
      FiniteCoverage Q e f i U V) ∧
    ¬ RapidPath Q e f i u v

/-- A local sufficient condition. No sequence of choices indexed by
pairs is requested, and no values of the output limits are prescribed. -/
def WeakLifts (Q : X → X → Prop) (e f i : X) :=
  ∀ u v, PointReached Q e f i u → PointReached Q e f i v → ¬ ¬ RapidPath Q e f i u v

theorem finite_coverage (h : Three Q e f i) {U V : Nat → X}
    (hu : PointRapid Q e f i U) (hv : PointRapid Q e f i V) :
    FiniteCoverage Q e f i U V :=
  ⟨finite_lift h hu hv,fun _ _ _ a le => finite_extend h hu hv a le,
    fun _ _ _ _ a b _ km kn => finite_agree h a b km kn⟩

theorem loop_iff_obstruction (h : Three Q e f i) :
    (∃ x, Q x x) ↔ Obstruction Q e f i := by
  constructor
  · rintro ⟨_,loop⟩
    obtain ⟨u,v,z,hu,hv,g,ho⟩ := path_of_loop h loop
    exact ⟨u,v,z,hu,hv,g,ho,fun _ _ a b => finite_coverage h a.1 b.1,
      fun rapid => rapid_path_nonzero h rapid g ho⟩
  · rintro ⟨_,_,_,_,_,g,ho,_⟩
    exact loop_of_sum h g ho

theorem irreflexive (h : Three Q e f i) (lifts : WeakLifts Q e f i) : ∀ x, ¬ Q x x :=
  (no_loop_iff_path h).mpr (fun u v _ hu hv g ho =>
    lifts u v hu hv (fun rapid => rapid_path_nonzero h rapid g ho))

theorem row_laws (h : Three Q e f i) (lifts : WeakLifts Q e f i) :
    RowPoint.MetricLaws Q e f :=
  h.row_laws_iff.mpr (irreflexive h lifts)

theorem metric_iff_stable (h : Three Q e f i) (lifts : WeakLifts Q e f i) :
    MetricLaws Q e f ↔ StableEquality X :=
  ⟨h.stable_of_metric,fun stable => h.metric_iff_clean_stable.mpr ⟨irreflexive h lifts,stable⟩⟩

theorem triple_definite (h : Three Q e f i) (lifts : WeakLifts Q e f i) :
    TripleDefinite Q e f :=
  h.no_loop_iff_triple.mp (irreflexive h lifts)

theorem anisotropy (h : Three Q e f i) (lifts : WeakLifts Q e f i)
    (pair : Pairing Q e f x x z) : Origin Q z ↔ Origin Q x :=
  h.definite_of_no_loop (irreflexive h lifts) pair

#print axioms FiniteCoverage
#print axioms Obstruction
#print axioms WeakLifts
#print axioms finite_coverage
#print axioms loop_iff_obstruction
#print axioms irreflexive
#print axioms row_laws
#print axioms metric_iff_stable
#print axioms triple_definite
#print axioms anisotropy
end Concise.NativeIncidenceDiagram.LocalBook.Profile
