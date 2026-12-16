import JointDegreeShare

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

/-- The complement comparison has an exact formulation in terms of
    the response at saturation and the measured compact quadrance.
    It can be tested on an individual label before exact return. -/
theorem joint_degree_balance_iff (g : DiagonalClosed (Links K) K e f o) (d : X) :
    (∃ a, Shell K e f e d a ∧ SquareValue (Links K) e f a ∧
      ∃ b, Plus (Links K) e f b a d ∧ NormBelow (Links K) e f a b) ↔
    ∃ a w t u v, Shell K e f e d a ∧ SquareValue (Links K) e f a ∧
      Temperature.Response K e f e 1 1 w ∧ Times (Links K) e f d w e ∧
      Times (Links K) e f a w t ∧ Projective.metric (Links K) e true o e u v ∧
      NormBelow (Links K) e f t u := by
  have p := g.1.spine
  have anc := g.1.contact
  constructor
  · rintro ⟨a,s,sa,b,total,cap⟩
    obtain ⟨w,resp,dw⟩ := joint_degree_weight g s sa
    obtain ⟨t,aw⟩ := p.product (norm_square_fixed p sa).1 (product_axes dw).2
    obtain ⟨u,v,metric,_⟩ := (signed_domains p anc o e).1
    exact ⟨a,w,t,u,v,s,sa,resp,dw,aw,metric,
      (joint_degree_share p anc g.order total dw resp.1 aw metric).mpr cap⟩
  rintro ⟨a,w,t,u,v,s,sa,resp,dw,aw,metric,cap⟩
  obtain ⟨h,b,_,_,total⟩ := s.2
  exact ⟨a,s,sa,b,total,
    (joint_degree_share p anc g.order total dw resp.1 aw metric).mp cap⟩

/-- Test saturation on the first shell and distinguish opposite
    shifts. Neither test mentions a degree or a target output. -/
theorem joint_degree_thermal :
    ReturnsAt K e f o ↔ DiagonalClosed (Links K) K e f o ∧
      (∀ d, K e e d → ∃ a w t u v, Shell K e f e d a ∧ SquareValue (Links K) e f a ∧
        Temperature.Response K e f e 1 1 w ∧ Times (Links K) e f d w e ∧
        Times (Links K) e f a w t ∧ Projective.metric (Links K) e true o e u v ∧
        NormBelow (Links K) e f t u) ∧
      (∀ x m, Plus (Links K) e f e m o → Plus (Links K) e f e x m → ¬ K x e e) := by
  refine joint_degree_iff.trans ?_
  constructor
  · rintro ⟨g,bal,opp⟩
    exact ⟨g,fun d cell => (joint_degree_balance_iff g d).mp (bal d cell),opp⟩
  rintro ⟨g,bal,opp⟩
  exact ⟨g,fun d cell => (joint_degree_balance_iff g d).mpr (bal d cell),opp⟩

#print axioms joint_degree_balance_iff
#print axioms joint_degree_thermal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
