import SectorDepth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X I J : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c m n : X}

variable {R : (I → X) → Prop}

theorem sector_unit_graph (onBit : SectorBit Q e) (R : (I → X) → Prop) (x : I → X) :
    SectorGraph Q R x e ↔ R x :=
  ⟨fun eq => eq.mp onBit,fun h => ⟨fun _ => h,fun _ => onBit⟩⟩

/-- The two answers must be different at every input, even before
    assuming that any diagram recognizes this graph. -/
theorem sector_opposite (onBit : SectorBit Q e) (offBit : ¬ SectorBit Q o)
    (R : (I → X) → Prop) (x : I → X) : SectorDiff e o (SectorGraph Q R) x := by
  intro eq
  have no : ¬ R x := fun h => offBit ((eq.mp ((sector_unit_graph onBit R x).mpr h)).mpr h)
  have blank : SectorGraph Q R x o :=
    ⟨fun t => (offBit t).elim,fun t => (no t).elim⟩
  exact no ((sector_unit_graph onBit R x).mp (eq.mpr blank))

theorem sector_no_free_test (w : rw_marked Q e o f M D P)
    (onBit : SectorBit Q e) (offBit : ¬ SectorBit Q o) (zero : SameRow Q n o) :
    ¬ SectorTest Q e o L n (SectorGraph Q R) := by
  intro test
  exact sector_opposite onBit offBit R (fun _ => o)
    (sector_flat (sector_constant w test zero) _ _ _)

/-- Equality of the two attainable budget sets after one successor.
    No minimum, optimizer, or external order is assumed. -/
theorem sector_exact (w : rw_marked Q e o f M D P)
    (read : ∀ x, SectorHit L x ∨ ¬ SectorHit L x)
    (link : ∀ x, SectorHit L x ↔ SectorBit Q x)
    (onBit : SectorBit Q e) (offBit : ¬ SectorBit Q o)
    (hn : rc_count Q e o n) (step : IntrinsicSum Q n e m) :
    SectorFind Q e o L n R ↔ SectorTest Q e o L m (SectorGraph Q R) := by
  refine ⟨fun find => sector_compile link find step,?_⟩
  intro test
  obtain ⟨A,find,law⟩ := sector_prune w read ((link e).mpr onBit) hn test step
  exact sector_congr find (fun x _ =>
    ((law x (sector_opposite onBit offBit R x)).trans (sector_unit_graph onBit R x)).symm)

/-- General specialization preserves the original budget. -/
theorem sector_project (read : ∀ x, SectorHit L x ∨ ¬ SectorHit L x)
    (onBit : SectorBit Q e) (test : SectorTest Q e o L n (SectorGraph Q R)) :
    SectorFind Q e o L n R :=
  sector_congr (sector_slice read test e) (fun x _ => (sector_unit_graph onBit R x).symm)

#print axioms sector_unit_graph
#print axioms sector_opposite
#print axioms sector_no_free_test
#print axioms sector_exact
#print axioms sector_project
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
