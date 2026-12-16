import SignedDiagEntry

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
open NativeIncidencePlane (Power)

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

open NativeIncidencePlane (Same)
variable {M N : X → X → Prop}

/-- One motion and its partner keep all incidence probes consistent.
    The first motion takes e to z and then z to a. -/
def pr_trial (Q : X → X → Prop) (e z a : X) :=
  ∃ M N, Covers M ∧ LineMotion Q N ∧
    (∀ {x y u v}, M x u → N y v → SameProbes Q x y u v) ∧ M e z ∧ M z a

/-- The possible two-step endpoints cover this pencil away from the origin. -/
def pr_repeat (Q : X → X → Prop) (e : X) :=
  ∀ a, Radial Q e a → ¬ Origin Q a → ∃ z, pr_trial Q e z a

theorem pr_edge (read : SameProbes Q x y u v) : Q x y ↔ Q u v :=
  (identity_probe _ _).symm.trans ((read Eq (identity_dilation Q)).trans (identity_probe _ _))

theorem pr_neighbor (n : LineMotion Q N)
    (read : ∀ {x y u v}, M x u → N y v → SameProbes Q x y u v)
    (xu : M x u) (yv : M y v) : CommonNeighbor Q x y ↔ CommonNeighbor Q u v := by
  constructor
  · rintro ⟨t,h,g⟩
    obtain ⟨_,w⟩ := n.1 t
    exact ⟨_,(pr_edge (read xu w)).mp h,(pr_edge (read yv w)).mp g⟩
  rintro ⟨t,h,g⟩
  obtain ⟨_,w⟩ := n.2.1 t
  exact ⟨_,(pr_edge (read xu w)).mpr h,(pr_edge (read yv w)).mpr g⟩

theorem pr_origin (n : LineMotion Q N)
    (read : ∀ {x y u v}, M x u → N y v → SameProbes Q x y u v)
    (xu : M x u) : Origin Q x ↔ Origin Q u := by
  constructor
  · intro zero v h
    obtain ⟨_,j⟩ := n.2.1 v
    exact zero _ ((pr_edge (read xu j)).mpr h)
  intro zero y h
  obtain ⟨_,j⟩ := n.1 y
  exact zero _ ((pr_edge (read xu j)).mp h)

theorem pr_parallel (sym : ∀ {x y}, Q x y → Q y x)
    (m : Covers M) (n : LineMotion Q N)
    (read : ∀ {x y u v}, M x u → N y v → SameProbes Q x y u v) :
    Generation.Parallel Q M := by
  have hit {x y k t} (h : Same Q k x y) (al : Aligned Q k t) : Q x t ↔ Q y t := by
    obtain ⟨v,rv,g⟩ := al
    exact (show Q x t ↔ Q x v from
      ⟨fun i => sym ((g x).mpr (sym i)),fun i => sym ((g x).mp (sym i))⟩).trans
      ((h v rv).trans ⟨fun i => sym ((g y).mp (sym i)),fun i => sym ((g y).mpr (sym i))⟩)
  refine ⟨m.1,m.2,?_⟩
  intro k x y u v _ xu yv
  constructor
  · intro h t rt
    obtain ⟨s,st⟩ := n.2.1 t
    have hs := hit h ((n.2.2 st k).mpr ⟨_,rt,fun _ => Iff.rfl⟩)
    exact (pr_edge (read xu st)).symm.trans (hs.trans (pr_edge (read yv st)))
  intro h t rt
  obtain ⟨s,ts⟩ := n.1 t
  have hs := hit h ((n.2.2 ts k).mp ⟨_,rt,fun _ => Iff.rfl⟩)
  exact (pr_edge (read xu ts)).trans (hs.trans (pr_edge (read yv ts)).symm)

theorem pr_fixes (ho : Origin Q o) (axis : DistinctAxis Q e)
    (m : Covers M) (n : LineMotion Q N)
    (read : ∀ {x y u v}, M x u → N y v → SameProbes Q x y u v) : M o o := by
  obtain ⟨x,ox⟩ := m.1 o
  have z := (pr_origin n read ox).mp ho
  have eq : x=o := axis (zero_axis ho) fun t =>
    ⟨fun h => (z t h).elim,fun h => (ho t h).elim⟩
  exact eq ▸ ox

/-- Reconstruct all pivot moves before developing scalar operations. -/
theorem pr_pivot (sym : ∀ {x y}, Q x y → Q y x)
    (ho : Origin Q o) (axis : DistinctAxis Q e) (test : pr_repeat Q e) :
    WeakPivotMoves Q e o := by
  intro a ra na
  obtain ⟨z,M,N,m,n,read,ez,za⟩ := test _ ra na
  have par := pr_parallel sym m n read
  have oo := pr_fixes ho axis m n read
  refine ⟨_,parallel_join par (parallel_reverse par),⟨o,oo,oo⟩,⟨z,ez,za⟩,?_⟩
  rintro x y ⟨_,xu,uy⟩
  exact not_congr ((pr_neighbor n read ez xu).trans (pr_neighbor n read za uy))

theorem pr_unit (edge : ∃ x y, Q x y) (test : pr_repeat Q e) : ¬ Origin Q e := by
  intro he
  obtain ⟨x,y,h⟩ := edge
  have nx : ¬ Origin Q x := fun n => n _ h
  obtain ⟨_,_,_,_,n,read,ez,zx⟩ :=
    test _ (.inr (fun r => r.elim fun _ g => he _ g.1)) nx
  exact nx ((pr_origin n read zx).mp ((pr_origin n read ez).mp he))

#print axioms pr_trial
#print axioms pr_repeat
#print axioms pr_edge
#print axioms pr_neighbor
#print axioms pr_origin
#print axioms pr_parallel
#print axioms pr_fixes
#print axioms pr_pivot
#print axioms pr_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
