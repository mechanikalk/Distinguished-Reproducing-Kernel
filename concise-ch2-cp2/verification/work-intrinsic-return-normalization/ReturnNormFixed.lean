import ReturnNormReversal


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

/-- Rotate any fixed scalar onto the tested skew axis.
    Multiplication by the recovered phase preserves its norm. -/
theorem nr_fixed (r : ReturnsAt K e f o)
    (test : ∀ x, nr_reversal K x → ¬ Origin (Links K) x → nr_meet K e x)
    (ph : AxialPhase (Links K) e f o i)
    (fa : Adjoint (Links K) e f a a) (aa : Times (Links K) e f a a u)
    (eu : Plus (Links K) e f e u t) :
    ∃ b, SquareValue (Links K) e f b ∧ Times (Links K) e f b b t := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨j,ij,unit,sign⟩ := ph
  obtain ⟨x,ia⟩ := p.product ij.radial fa.1
  obtain ⟨y,aj⟩ := p.product fa.1 ij.1
  have xy := ij.product p fa ia aj
  have neg := p.right_dist sign ia (ab aj) (p.times_zero_left fa.1)
  have pair := square_combine p (unit_central ab) fa unit aa ia aj (p.unit_left (product_axis aa))
  have rev := (nr_reversal_iff r).mpr ⟨_,xy,neg⟩
  exact (ordered_heat_point r (line_pair p xy.radial xy pair) eu).mp
    ((nr_meet_iff r).mp (nr_reversal_meet r test rev))

theorem nr_fixed_div (p : Spine Q e f o) (ab : Abelian Q e f)
    (fa : Adjoint Q e f a a) (fb : Adjoint Q e f b b) (na : ¬ Origin Q a)
    (ac : Times Q e f a c b) : Adjoint Q e f c c := by
  obtain ⟨_,cc⟩ := adjoint_exists p (product_axes ac).2
  obtain ⟨_,ca⟩ := p.product cc.1 fa.1
  have eq := adjoint_unique p (fa.product p cc ac ca) fb
  exact (p.cancel_right na (eq ▸ ca) (ab ac)) ▸ cc

#print axioms nr_fixed
#print axioms nr_fixed_div
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
