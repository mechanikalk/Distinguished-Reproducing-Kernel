import ReturnSubplaneZero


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
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

theorem gp_plus (s : Start Q e f o) (t : Start R E F O) (m : gp_axis Q e f R E F T)
    (i : T x x') (j : T y y') (k : T z z') :
    Projective.plus Q e x y z ↔ Projective.plus R E x' y' z' := by
  have p := s.1.spine
  have q := t.1.spine
  exact (p.incidence.projective_plus p.moves _ _ _).trans
    ((gp_add m i j k).trans (q.incidence.projective_plus q.moves _ _ _).symm)

theorem gp_times (s : Start Q e f o) (t : Start R E F O) (m : gp_axis Q e f R E F T)
    (i : T x x') (j : T y y') (k : T z z') :
    Projective.times Q e x y z ↔ Projective.times R E x' y' z' := by
  have p := s.1.spine
  have q := t.1.spine
  exact (p.incidence.projective_times p.moves _ _ _).trans
    ((gp_mul m i j k).trans (q.incidence.projective_times q.moves _ _ _).symm)

theorem gp_conjugate (s : Start Q e f o) (t : Start R E F O) (m : gp_axis Q e f R E F T)
    (i : T x x') (j : T y y') :
    Projective.star Q e x y ↔ Projective.star R E x' y' := by
  have p := s.1.spine
  have q := t.1.spine
  exact ((projective_star_iff p).trans (conjugate_iff p s.from_contact)).trans
    ((gp_star m i j).trans ((projective_star_iff q).trans (conjugate_iff q t.from_contact)).symm)

theorem gp_product (s : Start Q e f o) (t : Start R E F O) (m : gp_axis Q e f R E F T)
    (i : T x x') (j : T y y') (p : Projective.times Q e x y z) :
    ∃ w, T z w ∧ Projective.times R E x' y' w := by
  have g := s.1.spine
  obtain ⟨w,k⟩ := gp_total m (product_axis ((g.incidence.projective_times g.moves _ _ _).mp p))
  exact ⟨w,k,(gp_times s t m i j k).mp p⟩

theorem gp_cubed (s : Start Q e f o) (t : Start R E F O) (m : gp_axis Q e f R E F T)
    (i : T x x') (p : Cube Q e x z) : ∃ w, T z w ∧ Cube R E x' w := by
  obtain ⟨a,b,c⟩ := p
  obtain ⟨u,j,l⟩ := gp_product s t m i i b
  obtain ⟨w,k,r⟩ := gp_product s t m j i c
  exact ⟨w,k,u,l,r⟩

/-- Equality of outputs follows from the unique value on the target
    and the injectivity of the arithmetic comparison. -/
theorem gp_test (m : gp_axis Q e f R E F T)
    (a : AxisValue Q e U) (b : AxisValue R E V)
    (forward : ∀ {v w}, T v w → U v → V w) (l : T z z') :
    U z ↔ V z' := by
  refine ⟨forward l,?_⟩
  intro c
  obtain ⟨x,rx,u,_⟩ := a
  obtain ⟨y,_,_,only⟩ := b
  obtain ⟨w,k⟩ := gp_total m rx
  have eq := (only w (forward k u)).trans (only _ c).symm
  exact (gp_inj m (eq ▸ k : T x z') l) ▸ u

#print axioms gp_plus
#print axioms gp_times
#print axioms gp_conjugate
#print axioms gp_product
#print axioms gp_cubed
#print axioms gp_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
