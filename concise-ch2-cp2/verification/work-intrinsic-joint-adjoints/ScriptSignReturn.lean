import ScriptSignGrowth
import ScriptSignQuadratic

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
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


open Positive ReversalAxis
variable {D M N U V : X → X → Prop}

/-- No frame, phase, sign, or generator occurs in the right hand
    side. Each change of the two inputs, keeping every old label,
    factors in both legs by repeating one linked change. -/
theorem script_sign_whole (r : ReturnsAt K e f o) :
    positive_joint K ↔ ∀ M N, LinkedPair K M N →
      ∃ A B, LinkedPair K A B ∧
      (∀ x y, Chain A A x y ↔ SaturateRows (Links K) M x y) ∧
      (∀ x y, Chain B B x y ↔ SaturateRows (Links K) N x y) := by
  constructor
  · intro joint M N m
    obtain ⟨y,ey⟩ := m.1.1 e
    obtain ⟨_,_,_,ab,ez,zy⟩ := (script_sign_one_iff r r.spine.unit).mp joint y ⟨_,_,m,ey⟩
    obtain ⟨_,_,n,_,_,left,right⟩ := script_sign_double r r.spine.unit m ey ab ez zy
    exact ⟨_,_,n,left,right⟩
  intro half
  apply (script_sign_one_iff r r.spine.unit).mpr
  rintro y ⟨M,N,m,ey⟩
  obtain ⟨A,B,ab,left,_⟩ := half M N m
  obtain ⟨z,ez,zy⟩ := (left e y).mpr ⟨_,ey,fun _ => Iff.rfl⟩
  exact ⟨A,B,z,ab,ez,zy⟩

theorem script_sign_some (r : ReturnsAt K e f o) :
    (∃ x, script_sign_growth K x) ↔ positive_joint K :=
  ⟨fun h => h.elim fun _ grow => script_sign_single r grow,
    fun joint => ⟨e,(script_sign_growth_iff r).mpr ⟨r.spine.unit,joint⟩⟩⟩

/-- The exact tests on four cells and a new diagonal now have one
    equivalent symmetry test, independent of the marked frame. -/
theorem script_sign_solution (r : ReturnsAt K e f o) :
    (∃ x, script_sign_growth K x) ↔ positive_four K e f o ∧ positive_expand K e :=
  (script_sign_some r).trans (positive_expand_joint r)

/-- One solution for every monic quadratic conversely suffices
    for the fresh intermediate rule on the whole table. -/
theorem script_sign_monic_iff (r : ReturnsAt K e f o) :
    let Q := Links K
    (∃ x, script_sign_growth K x) ↔
      ∀ b c, Radial Q e b → Radial Q e c →
        ∃ x i j k, Times Q e f x x i ∧ Times Q e f b x j ∧
          Plus Q e f i j k ∧ Plus Q e f k c o := by
  intro Q
  refine (script_sign_some r).trans ?_
  constructor
  · intro joint b c rb rc
    obtain ⟨u,v,_,_,roots⟩ := script_sign_quadratic r joint b c rb rc
    exact ⟨u,(roots u).mpr (.inl rfl)⟩
  intro monic
  apply script_sign_from_squares r
  intro a ra
  have p := r.spine
  have op := Seed.moves p.incidence p.moves
  have ro : Radial (Links K) e o := zero_axis p.origin
  obtain ⟨c,ac⟩ := op.solve p.origin ra ro
  obtain ⟨x,i,j,k,xx,ox,ij,kc⟩ := monic o c ro ((op.vertical p.origin).mpr ac).axes.2.1
  obtain rfl := p.incidence.rays.single ox (p.times_zero_left (product_axes xx).1)
  obtain rfl := op.single p.origin ij (op.plus_zero (product_axis xx) p.origin)
  have eq := op.cancel p.origin (op.commute p.origin kc) (op.commute p.origin ac)
  exact ⟨x,eq ▸ xx⟩

#print axioms script_sign_whole
#print axioms script_sign_some
#print axioms script_sign_solution
#print axioms script_sign_monic_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
