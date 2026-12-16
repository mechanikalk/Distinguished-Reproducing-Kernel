import ReturnFibreBuild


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

/-- Reorienting a pair leaves the measured spread unchanged. -/
theorem fr_move (r : ReturnsAt K e f o) (m : Transport K D) (xu : D x u) (yv : D y v) :
    ReadS K x y a ↔ ReadS K u v a := by
  obtain ⟨p,anc,ab,ag⟩ := geometry r
  have g := (read_both p anc ab true ag).2
  exact (g x y a).trans (((ordered_geometry_metrics r m true).2.2.2.2.2 xu yv a).trans
    (g u v a).symm)

/-- For a fixed product t, every represented first spread between
    t and the unit can be realized by an actual point in the chart. -/
theorem fr_realize (r : ReturnsAt K e f o) (nx : x≠o) (ox : ReadS K o x t)
    (sh : SquareValue (Links K) e f h) (he : NormBelow (Links K) e f h e)
    (th : NormBelow (Links K) e f t h) (hk : Times (Links K) e f h k t) :
    ∃ y, ReadS K o y h ∧ ReadS K y x k := by
  obtain ⟨u,D,g,xu,dir⟩ := r.rawOrient x
  have m := (r.coupled_iff D).mp g
  have b := Transport.links m
  have oo := r.spine.bridge_pin b
  have nu : ¬ Origin (Links K) u := fun z => nx (r.spine.pin ((b.origin xu).mpr z))
  have ru := (r.spine.aligned_axis u).mp dir
  obtain ⟨v,ov,vu⟩ := fr_radial r ru nu ((fr_move r m oo xu).mp ox) sh he th hk
  obtain ⟨y,yv⟩ := b.right v
  exact ⟨y,(fr_move r m oo yv).mpr ov,(fr_move r m yv xu).mpr vu⟩

/-- The interval is exact. The second factor is already determined
    by the first one and the old reading. -/
theorem fr_range (r : ReturnsAt K e f o) (nx : x≠o) (ox : ReadS K o x t)
    (hk : Times (Links K) e f h k t) :
    (∃ y, ReadS K o y h ∧ ReadS K y x k) ↔
    SquareValue (Links K) e f h ∧ NormBelow (Links K) e f h e ∧ NormBelow (Links K) e f t h := by
  refine ⟨?_,fun ⟨s,u,l⟩ => fr_realize r nx ox s u l hk⟩
  rintro ⟨_,oy,yx⟩
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨sh,he⟩ := fr_interval r oy
  exact ⟨sh,he,norm_mul p (unit_central ab) sh hk (p.unit_right (product_axes hk).1)
    (fr_interval r yx).2⟩

#print axioms fr_move
#print axioms fr_realize
#print axioms fr_range
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
