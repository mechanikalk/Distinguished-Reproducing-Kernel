import JointDegreeThermal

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

/-- Linear outputs retain the negative shift, yet fail exact return. -/
theorem joint_degree_linear (d : DualTests Q e f o) :
    let L := AtIndex Q e f o e
    OrbitSource L e f o ∧ Equivalent Q (Links L) ∧ ¬ ReturnsAt L e f o ∧
      ∀ x m, Plus (Links L) e f e m o → Plus (Links L) e f e x m → ¬ L x e e := by
  intro L
  obtain ⟨s,eq,no⟩ := first_power_source d
  refine ⟨s,eq,no,?_⟩
  intro x m neg shift cell
  have p := s.diagonal.1.spine
  have a := s.diagonal.1.contact
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  have op := Seed.moves p.incidence p.moves
  have ne := (joint_degree_minus p neg).2
  have rm := ((add _ _ _).mpr neg).2.1
  have step := (add _ _ _).mpr (op.commute p.origin
    (op.plus_zero (show Radial (Links L) e e from .inl rfl) p.origin))
  have z : Projective.exponent (Links L) e m o e := ⟨rm,.zero p.origin⟩
  have pow : Projective.exponent (Links L) e m e m :=
    ⟨rm,z.2.next step ((mul _ _ _).mpr (p.unit_left rm))⟩
  have hit : L x e m := (power_index_along d eq e x e m).mpr
    ((shift_column p a shift).mpr
      (((shear_arithmetic p a s.diagonal.order).powers _ _ _).mpr pow))
  exact ne ((at_index d (joint_degree_one d.1.geometry.spine)).power_single x e m e hit cell)

/-- For quadratic outputs the shell is zero. Its weighted share
    therefore meets the bound, yet these outputs fail exact return. -/
theorem joint_degree_quadratic (d : DualTests Q e f o) (two : Plus Q e f e e h) :
    let L := AtIndex Q e f o h
    OrbitSource L e f o ∧ Equivalent Q (Links L) ∧ ¬ ReturnsAt L e f o ∧
      ∀ z, L e e z → Shell L e f e z o ∧ SquareValue (Links L) e f o ∧
        ∃ b, Plus (Links L) e f b o z ∧ NormBelow (Links L) e f o b := by
  intro L
  have p := d.1.geometry.spine
  have mh := second_point p two
  obtain ⟨s,eq⟩ := power_source d mh
  refine ⟨s,eq,fun r => adjacent_distinct p ((power_return_iff d mh two).mp r) rfl,?_⟩
  intro z cell
  have q := s.diagonal.1.spine
  have a := s.diagonal.1.contact
  have step := (q.incidence.projective_plus q.moves _ _ _).mp
    ((eq.plus e e e h).mp ((p.incidence.projective_plus p.moves _ _ _).mpr two))
  obtain ⟨c,sq⟩ := q.product step.1 step.1
  have value := (degree_diagonal q a s.diagonal.order step (second_point q step) c).mpr
    (joint_degree_square q step sq)
  have hit := (power_index_along d eq h e e c).mpr value
  obtain rfl := (at_index d mh).power_single e e z c cell hit
  have op := Seed.moves q.incidence q.moves
  have total := op.plus_zero (product_axis sq) q.origin
  have sh := square_sum q a (unit_square q) (unit_square q) step
  have sc := square_sum q a sh sh
    (q.left_dist step (q.unit_right step.1) (q.unit_right step.1) sq)
  exact ⟨⟨cell,h,_,q.unit_form step,sq,total⟩,
    ⟨_,_,adjoint_zero q,q.times_zero_left (zero_axis q.origin)⟩,
    _,total,_,sc,op.commute q.origin total⟩

#print axioms joint_degree_linear
#print axioms joint_degree_quadratic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
