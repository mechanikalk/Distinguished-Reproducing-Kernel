import ReturnShiftEdge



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


variable {L A B : X → X → X → Prop} {s s' : Bool}

/-- Reversing all columns preserves every relation satisfying the
    sum rules. Common tests are reindexed by reversal, and the tests
    on a fixed line are preserved by parallel transport. -/
theorem sh_probes (p : Spine Q e f o) {R : X → X → Prop}
    (col : ∀ {y b}, IntrinsicSum Q y b o → ∀ x, R x y ↔ Q x b)
    (T : X → X → X → Prop) : ProbeSum R T ↔ ProbeSum Q T := by
  have n := negate_bridge p
  have row {x a : X} (xa : IntrinsicSum Q x a o) (y : X) : R x y ↔ Q a y := by
    obtain ⟨b,yb⟩ := n.left y
    exact (col yb x).trans (n.edge xa (negate_reverse p yb))
  have zero (x : X) : Origin R x ↔ Origin Q x := by
    constructor
    · intro hz b edge
      obtain ⟨y,yb⟩ := n.right b
      exact hz y ((col yb x).mpr edge)
    intro hz y edge
    obtain ⟨b,yb⟩ := n.left y
    exact hz b ((col yb x).mp edge)
  have ray (x y : X) : Radial R x y ↔ Radial Q x y := by
    refine or_congr Iff.rfl (not_congr ?_)
    constructor
    · rintro ⟨z,xz,yz⟩
      obtain ⟨b,zb⟩ := n.left z
      exact ⟨b,(col zb x).mp xz,(col zb y).mp yz⟩
    rintro ⟨b,xb,yb⟩
    obtain ⟨z,zb⟩ := n.right b
    exact ⟨z,(col zb x).mpr xb,(col zb y).mpr yb⟩
  have test {k : X} (nk : ¬ Origin Q k) (x y : X) : Same R k x y ↔ Same Q k x y := by
    obtain ⟨a,xa⟩ := n.left x
    obtain ⟨b,yb⟩ := n.left y
    refine Iff.trans ?_ ((negate_parallel p).compare nk xa yb).symm
    constructor
    · intro h t rt
      exact (row xa t).symm.trans ((h t ((ray k t).mpr rt)).trans (row yb t))
    intro h t rt
    exact (row xa t).trans ((h t ((ray k t).mp rt)).trans (row yb t).symm)
  constructor
  · intro h
    refine ⟨h.total,fun hz => h.zero ((zero _).mpr hz),?_⟩
    intro k x u y v z w nk left right s t
    exact (test nk z w).mp (h.compatible (fun hz => nk ((zero k).mp hz))
      ((test nk x u).mpr left) ((test nk y v).mpr right) s t)
  intro h
  refine ⟨h.total,fun hz => h.zero ((zero _).mp hz),?_⟩
  intro k x u y v z w nk left right s t
  have nz : ¬ Origin Q k := fun hz => nk ((zero k).mpr hz)
  exact (test nz z w).mpr (h.compatible nz
    ((test nz x u).mp left) ((test nz y v).mp right) s t)

/-- The same ternary sum relation is recovered from either signed table. -/
theorem sh_sum (du : Partners K L e f o) (x y z : X) :
    IntrinsicSum (Links L) x y z ↔ IntrinsicSum (Links K) x y z :=
  exists_congr fun T => and_congr
    (sh_probes (datum_returns_at du.1).spine (fun yb => sh_col du yb) T) Iff.rfl

#print axioms sh_probes
#print axioms sh_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
