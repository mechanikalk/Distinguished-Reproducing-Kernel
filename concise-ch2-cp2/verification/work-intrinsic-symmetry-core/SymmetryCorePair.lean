import SymmetryTrackEntry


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

/-- Two motions along directions. Only incidence of the moved
    arguments has to agree. No family of dilations occurs here. -/
def sc_pair (Q M N : X → X → Prop) :=
  LineMotion Q M ∧ LineMotion Q N ∧
  ∀ {x y u v}, M x u → N y v → (Q x y ↔ Q u v)

/-- Read the graph after applying the first half of any pair.
    A turn respects all those readings at once. -/
def sc_turn (Q D : X → X → Prop) :=
  (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧
    ∀ {x y u v}, D x u → D y v → ∀ M N, sc_pair Q M N →
      (ProbeHit Q M x y ↔ ProbeHit Q M u v)

/-- The two applications of M must reproduce the target in
    every frame U. The same M serves the entire orbit. -/
def sc_repeat (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ M N, sc_pair Q M N ∧
    ∀ U V, sc_pair Q U V → ∀ b,
      U a b ↔ ∃ t u v, U e t ∧ M t u ∧ M u v ∧ SameRow Q v b

theorem sc_refl (Q : X → X → Prop) : sc_pair Q Eq Eq := by
  have m : LineMotion Q Eq := ⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,
    fun h k => h ▸ Iff.rfl⟩
  exact ⟨m,m,fun a b => by cases a; cases b; exact Iff.rfl⟩

theorem sc_basic (m : rl_pair Q M N) : sc_pair Q M N :=
  ⟨m.1,m.2.1,fun h k => pr_edge (m.2.2 h k).1⟩

theorem sc_origin (m : sc_pair Q M N) (xu : M x u) :
    Origin Q x ↔ Origin Q u := by
  constructor
  · intro z v h
    obtain ⟨y,yv⟩ := m.2.1.2.1 v
    exact z _ ((m.2.2 xu yv).mpr h)
  intro z y h
  obtain ⟨v,yv⟩ := m.2.1.1 y
  exact z _ ((m.2.2 xu yv).mp h)

theorem sc_swap (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) : sc_pair Q N M :=
  ⟨m.2.1,m.1,fun a b => ⟨fun h => sym _ _ ((m.2.2 b a).mp (sym _ _ h)),
    fun h => sym _ _ ((m.2.2 b a).mpr (sym _ _ h))⟩⟩

theorem sc_row (m : sc_pair Q M N) (xy : M x y) (xz : M x z) : SameRow Q y z := by
  intro t
  obtain ⟨u,ut⟩ := m.2.1.2.1 t
  exact (m.2.2 xy ut).symm.trans (m.2.2 xz ut)

theorem sc_line (s : Equivalent Q (Links K)) (m : LineMotion Q M) :
    LineMotion (Links K) M :=
  ⟨m.1,m.2.1,fun h k => (aligned_change s k _).symm.trans
    ((m.2.2 h k).trans (aligned_change s k _))⟩

theorem sc_link (sym : ∀ x y, Q x y → Q y x) (s : Equivalent Q (Links (sx_edges Q e o)))
    (m : sc_pair Q M N) : LinkedPair (sx_edges Q e o) M N := by
  have n := sc_swap sym m
  exact ⟨sc_line s m.1,sc_line s m.2.1,fun a b z =>
    ⟨sx_rows (m.2.2 a b) (sc_origin m a) z,sx_rows (n.2.2 b a) (sc_origin n b) z⟩⟩

theorem sc_pair_of (s : Equivalent Q (Links K)) (m : LinkedPair K M N) : sc_pair Q M N := by
  have back {T : X → X → Prop} (t : LineMotion (Links K) T) : LineMotion Q T :=
    ⟨t.1,t.2.1,fun h k => (aligned_change s k _).trans
      ((t.2.2 h k).trans (aligned_change s k _).symm)⟩
  exact ⟨back m.1,back m.2.1,fun a b => (s _ _).trans ((m.link a b).trans (s _ _).symm)⟩

#print axioms sc_pair
#print axioms sc_turn
#print axioms sc_repeat
#print axioms sc_refl
#print axioms sc_basic
#print axioms sc_origin
#print axioms sc_swap
#print axioms sc_row
#print axioms sc_line
#print axioms sc_link
#print axioms sc_pair_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
