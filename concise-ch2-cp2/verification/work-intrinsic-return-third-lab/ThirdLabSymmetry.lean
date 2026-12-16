import ReturnReadingCriterion
import ThirdLabTable

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)
open NativeIncidenceDiagram (Area)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest
open Positive ScriptSign
open ReversalAxis

namespace Twelve
open Concise.ThirdLab Concise.ThirdLab.Spot
variable {x y z k : Spot} {U V : Spot → Spot → Prop}

def shiftGraph (x y : Spot) := slide x = y
def cycleGraph (x y : Spot) := rotate x = y

theorem rotBridge : Bridge hit hit cycleGraph :=
  ⟨fun _ => ⟨_,rfl⟩, fun y => ⟨rotate (rotate y),rotate_thrice y⟩, by
    intro x y u v xu yv
    unfold cycleGraph at xu yv
    subst u v
    unfold hit
    rw [edge_turn]⟩

theorem tiltBridge : Bridge hit hit (fun x y => tilt x = y) :=
  ⟨fun _ => ⟨_,rfl⟩, fun y => ⟨tilt y,tilt_twice y⟩, by
    intro x y u v xu yv
    subst u v
    unfold hit
    rw [edge_tilt]⟩

/-- A bridge carrying the given labels, with injectivity for transport
    of statements involving equality. -/
def Can (x y : Spot) :=
  ∃ D, Bridge hit hit D ∧ (∀ {a b c}, D a c → D b c → a = b) ∧ D x y

theorem selfCan (x : Spot) : Can x x :=
  ⟨Eq, ⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,by
    intro i j a b ia jb
    subst a b
    exact Iff.rfl⟩,fun h g => h.trans g.symm,rfl⟩

theorem rotCan (x : Spot) : Can x (rotate x) := by
  refine ⟨cycleGraph,rotBridge,?_,rfl⟩
  intro a b c ac bc
  unfold cycleGraph at ac bc
  exact (rotate_thrice a).symm.trans
    ((congrArg (fun i => rotate (rotate i)) (ac.trans bc.symm)).trans (rotate_thrice b))

theorem tiltCan (x : Spot) : Can x (tilt x) := by
  refine ⟨_,tiltBridge,?_,rfl⟩
  intro a b c ac bc
  exact (tilt_twice a).symm.trans
    ((congrArg tilt (ac.trans bc.symm)).trans (tilt_twice b))

theorem runCan (a : Can x y) (b : Can y z) : Can x z := by
  obtain ⟨D,d,p,xy⟩ := a
  obtain ⟨E,e,q,yz⟩ := b
  refine ⟨_,rr_compose d e,?_,y,xy,yz⟩
  rintro a b c ⟨i,ai,ic⟩ ⟨j,bj,jc⟩
  have h := q ic jc
  subst j
  exact p ai bj

theorem toMark (x : Spot) : Can x A0 := by
  cases x
  · exact selfCan A0
  · exact runCan (tiltCan A1) (selfCan A0)
  · exact runCan (rotCan A2) (runCan (tiltCan B1) (runCan (rotCan B0) (runCan (rotCan C0) (selfCan A0))))
  · exact runCan (rotCan A3) (runCan (tiltCan B2) (runCan (rotCan B3) (runCan (rotCan C2) (runCan (tiltCan A1) (selfCan A0)))))
  · exact runCan (rotCan B0) (runCan (rotCan C0) (selfCan A0))
  · exact runCan (tiltCan B1) (runCan (rotCan B0) (runCan (rotCan C0) (selfCan A0)))
  · exact runCan (tiltCan B2) (runCan (rotCan B3) (runCan (rotCan C2) (runCan (tiltCan A1) (selfCan A0))))
  · exact runCan (rotCan B3) (runCan (rotCan C2) (runCan (tiltCan A1) (selfCan A0)))
  · exact runCan (rotCan C0) (selfCan A0)
  · exact runCan (rotCan C1) (runCan (rotCan A3) (runCan (tiltCan B2) (runCan (rotCan B3) (runCan (rotCan C2) (runCan (tiltCan A1) (selfCan A0))))))
  · exact runCan (rotCan C2) (runCan (tiltCan A1) (selfCan A0))
  · exact runCan (rotCan C3) (runCan (rotCan A2) (runCan (tiltCan B1) (runCan (rotCan B0) (runCan (rotCan C0) (selfCan A0)))))

theorem common (x y : Spot) : ∃ z, hit x z ∧ hit y z := by
  obtain ⟨D,d,_,xe⟩ := toMark x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨w,ew,bw⟩ := common0 b
  obtain ⟨t,tw⟩ := d.right w
  exact ⟨t,(d.edge xe tw).mpr ew,(d.edge yb tw).mpr bw⟩

theorem live (x : Spot) : ¬ Origin hit x := by
  obtain ⟨z,xz,_⟩ := common x x
  exact fun h => h z xz

theorem radial_eq (r : Radial hit x y) : x = y := by
  cases r with
  | inl h => exact h
  | inr h => exact (h (common x y)).elim

theorem quiet_of_miss (h : ¬ hit y x) : sx_quiet hit x y := by
  intro t rt
  have eq := radial_eq rt
  subst t
  exact h

theorem hidden (x y : Spot) :
    ∃ z, sx_quiet hit x z ∧ sx_quiet hit y z ∧ ¬ Origin hit z := by
  obtain ⟨D,d,_,xe⟩ := toMark x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨w,we,wb⟩ := miss0 b
  obtain ⟨t,tw⟩ := d.right w
  exact ⟨t,quiet_of_miss (fun h => we ((d.edge tw xe).mp h)),
    quiet_of_miss (fun h => wb ((d.edge tw yb).mp h)),live t⟩

theorem row_eq (r : SameRow hit x y) : x = y := by
  obtain ⟨D,d,p,xe⟩ := toMark x
  obtain ⟨b,yb⟩ := d.left y
  have row := (ir_push_row d xe yb).mp r
  have h := dominates0 b (fun t => (row t).mp)
  subst b
  exact p xe yb

theorem aln_eq (a : Aligned hit x y) : x = y := by
  obtain ⟨i,r,h⟩ := a
  exact (radial_eq r).trans (row_eq h)

theorem alignedSelf (x : Spot) : Aligned hit x x :=
  ⟨x,.inl rfl,fun _ => Iff.rfl⟩

theorem motionSelf (m : sc_pair hit U V) (x : Spot) : U x x := by
  obtain ⟨y,xy⟩ := m.1.1 x
  have h := aln_eq ((m.1.2.2 xy x).mp (alignedSelf x))
  subst y
  exact xy

#print axioms shiftGraph
#print axioms cycleGraph
#print axioms rotBridge
#print axioms tiltBridge
#print axioms Can
#print axioms selfCan
#print axioms rotCan
#print axioms tiltCan
#print axioms runCan
#print axioms toMark
#print axioms common
#print axioms live
#print axioms radial_eq
#print axioms quiet_of_miss
#print axioms hidden
#print axioms row_eq
#print axioms aln_eq
#print axioms alignedSelf
#print axioms motionSelf
end Twelve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

