import ReturnMidRepresentatives


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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

variable {L : X → X → X → Prop}

variable {R S T U V : X → X → Prop}


/-- In each symmetric incidence table there is a diagonal contact
    or a contact across the intrinsic origin of that same table. -/
def mi_visible (Q : X → X → Prop) :=
  ∀ M, sc_pair Q M (Reverse M) →
    (∃ x, ProbeHit Q M x x) ∨ mi_antipodal (ProbeHit Q M)

theorem mi_observe (du : Partners K L e f o) : mi_two (Links K) → mi_visible (Links K) := by
  intro two M m
  obtain ⟨S,_,s,_,_,loop,_,diff⟩ := mi_minus du
  rcases two Eq S M (mi_id _) s m with h|⟨_,g⟩|⟨_,g⟩
  · exact (diff h).elim
  · exact .inl (mi_diagonal_map g loop)
  exact .inr (mi_antipodal_map g.flip (mi_plus du).1)

theorem mi_cover (du : Partners K L e f o) : mi_visible (Links K) ↔ mi_test K L o := by
  have r := datum_returns_at du.1
  constructor
  · intro h M N m sw
    have l := mi_lift r m
    have t := mi_self r l sw
    have s := mi_lift r t
    obtain ⟨a,ea⟩ := m.1.1 e
    rcases h M t with loop|anti
    · exact .inl ((mi_compact r l ea).mpr ((mi_compact r s ea).mp ((mi_loop r).mp loop)))
    exact .inr ((mi_hyperbolic du l ea).mpr ((mi_hyperbolic du s ea).mp ((mi_anti du t).mp anti)))
  intro h M m
  obtain ⟨a,ea⟩ := m.1.1 e
  exact (h M _ m ⟨e,a,r.spine.unit,ea,ea⟩).imp (mi_loop r).mpr (mi_anti du m).mpr

theorem mi_pigeon (a : mi_same Q M R ∨ mi_same Q M S)
    (b : mi_same Q N R ∨ mi_same Q N S) (c : mi_same Q T R ∨ mi_same Q T S) :
    mi_same Q M N ∨ mi_same Q N T ∨ mi_same Q T M := by
  rcases a with ar|as'
  · rcases b with br|bs
    · exact .inl (mi_then ar (mi_flip br))
    exact .inr (c.elim (fun cr => .inr (mi_then cr (mi_flip ar)))
      (fun cs => .inl (mi_then bs (mi_flip cs))))
  rcases b with br|bs
  · exact .inr (c.elim (fun cr => .inl (mi_then br (mi_flip cr)))
      (fun cs => .inr (mi_then cs (mi_flip as'))))
  exact .inl (mi_then as' (mi_flip bs))

/-- Two possible incidences at a single pair suffice to determine
    the entire table up to a simultaneous reindexing. -/
theorem mi_classify (du : Partners K L e f o) :
    mi_two (Links K) ↔ mi_visible (Links K) := by
  refine ⟨mi_observe du,?_⟩
  intro test
  obtain ⟨S,b,s,es,neg,_⟩ := mi_minus du
  have classify (M) (m : sc_pair (Links K) M (Reverse M)) :
      mi_same (Links K) M Eq ∨ mi_same (Links K) M S :=
    (test M m).symm.imp (mi_to_plus du m) (mi_to_minus du m s es neg)
  intro M N T m n t
  exact mi_pigeon (classify M m) (classify N n) (classify T t)

theorem mi_count (du : Partners K L e f o) : mi_two (Links K) ↔ mi_test K L o :=
  (mi_classify du).trans (mi_cover du)

#print axioms mi_visible
#print axioms mi_observe
#print axioms mi_cover
#print axioms mi_pigeon
#print axioms mi_classify
#print axioms mi_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
