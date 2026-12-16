import RowsPole
import RayCells

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows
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
open Release RayCycle RowsTurn

/-- For a live row the two tests against its exchange are
    equivalent to a single oriented area vanishing. -/
theorem rows_two_signs (r : ReturnsAt K e f o) (nx : x ≠ o)
    (s : Cycle.Exchange (Links K) e f x z) (t : Cycle.Plane (Links K) e f o x y) :
    let I := Intercept (fun a b => K a b o) e f o
    I x z o e o ∧ I y z o e o ↔ Area (Links K) e f x y o := by
  have p := r.spine
  have live : ¬ Origin (Links K) x := fun h => nx (p.pin h)
  have l := unit_iff_perp r (x:=x) (y:=z) (fun a => (exchange_adjoint p s s a).mpr)
  have m := unit_iff_perp r (x:=y) (y:=z) (fun a => (mixed_self p s t a).mp)
  refine (and_congr ((rows_orthogonal r).trans l.symm)
    ((rows_orthogonal r).trans m.symm)).trans ?_
  exact (two_cells r live s t).trans ((gap_iff r live t).trans
    (rows_turn_zero_iff p (geometry r).2.2.1 live).symm)

/-- Only the first axis test changes between the exchange and the
    turn. The unit and zero outputs use the very same incidence cut. -/
theorem rows_joint (r : ReturnsAt K e f o) :
    let Q := fun a b => K a b o
    let I := Intercept Q e f o
    CentreRoots K ↔ ∃ x y z, x ≠ o ∧
      (∀ a b, Grid Q e f o a b →
        (Q z a ↔ Q x b) ∧ (Q z b ↔ Q x a) ∧ (Q y a ↔ I x b o e e) ∧ (Q y b ↔ Q x a)) ∧
      I x z o e o ∧ I y z o e o := by
  intro Q I
  refine (rows_turn_spatial_iff r).trans ?_
  constructor
  · rintro ⟨x,y,live,t,ar⟩
    have nx : x ≠ o := fun h => live (h.symm ▸ r.spine.origin)
    obtain ⟨z,s⟩ := exchange_total r.spine x
    refine ⟨x,y,z,nx,?_,(rows_two_signs r nx s t).mpr ar⟩
    intro a b g
    obtain ⟨l,m⟩ := (rows_axes r x z).1.mp s a b g
    exact ⟨l,m,(rows_axes r x y).2.mp t a b g⟩
  rintro ⟨x,y,z,nx,axes,cuts⟩
  have s := (rows_axes r x z).1.mpr (fun a b g => ⟨(axes a b g).1,(axes a b g).2.1⟩)
  have t := (rows_axes r x y).2.mpr (fun a b g => (axes a b g).2.2)
  exact ⟨x,y,fun h => nx (r.spine.pin h),t,(rows_two_signs r nx s t).mp cuts⟩

#print axioms rows_two_signs
#print axioms rows_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows
