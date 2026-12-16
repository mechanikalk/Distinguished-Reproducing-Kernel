import ScriptSignEntry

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

/-- Each multiplication by the shifted unit doubles the reading.
    Until the third doubling the possible outputs can be listed.
    All subsequent readings dominate that third output. -/
theorem joint_degree_ladder (p : Spine Q e f o) (anc : Anchor Q e)
    (two : Plus Q e f e e h) (four : Plus Q e f h h c) (eight : Plus Q e f c c u)
    (pow : Projective.exponent Q e h j d) :
    SquareValue Q e f d ∧ (d=e ∨ d=h ∨ d=c ∨ NormBelow Q e f u d) := by
  refine Projective.exponent_induction pow (fun _ z =>
      SquareValue Q e f z ∧ (z=e ∨ z=h ∨ z=c ∨ NormBelow Q e f u z))
    (fun _ _ => ⟨unit_square p,.inl rfl⟩) ?_
  intro i l a b _ ih _ prod
  have mul := (p.incidence.projective_times p.moves _ _ _).mp prod
  have one := p.unit_right (product_axes mul).1
  have dbl := p.left_dist two one one mul
  refine ⟨square_sum p anc ih.1 ih.1 dbl,?_⟩
  rcases ih.2 with rfl|rfl|rfl|le
  · exact .inr (.inl (p.incidence.single p.moves dbl two))
  · exact .inr (.inr (.inl (p.incidence.single p.moves dbl four)))
  · have eq := p.incidence.single p.moves dbl eight
    exact .inr (.inr (.inr (eq.symm ▸ norm_refl p eight.1)))
  exact .inr (.inr (.inr (norm_trans p anc le ⟨a,ih.1,dbl⟩)))

/-- Between the second and third doublings the only possible labels
    are the endpoints, even without a bound on the generated index. -/
theorem joint_degree_interval (p : Spine Q e f o) (anc : Anchor Q e)
    (two : Plus Q e f e e h) (four : Plus Q e f h h c) (eight : Plus Q e f c c u)
    (pow : Projective.exponent Q e h j d) (lo : NormBelow Q e f c d)
    (hi : NormBelow Q e f d u) : d=c ∨ d=u := by
  have nh : ¬ Origin Q h := by
    intro hz
    exact p.unit (anisotropic p (adjoint_unit p) (adjoint_unit p)
      (p.unit_left (.inl rfl)) (p.unit_left (.inl rfl)) two hz).1
  have hc : NormBelow Q e f h c := ⟨h,square_sum p anc (unit_square p) (unit_square p) two,four⟩
  have ne := (norm_strict p four).mpr nh
  rcases (joint_degree_ladder p anc two four eight pow).2 with rfl|rfl|rfl|le
  · exact (ne (norm_antisymm p hc (norm_trans p anc lo ⟨_,unit_square p,two⟩))).elim
  · exact (ne (norm_antisymm p hc lo)).elim
  · exact .inl rfl
  · exact .inr (norm_antisymm p hi le)

#print axioms joint_degree_ladder
#print axioms joint_degree_interval
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
