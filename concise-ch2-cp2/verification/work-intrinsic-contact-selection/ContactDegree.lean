import JointEntry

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

/-- Every power represented in the diagonal expansion reads the shifted
    input in the unit column. This uses containment of a whole branch,
    so different powers may still coexist before testing the column. -/
theorem contact_degree_column (g : DiagonalClosed Q K e f o)
    (two : Plus Q e f e e h) (cell : K e e d) (mj : SuccessorPoint Q e j)
    (diag : Projective.exponent Q e h j d)
    (shift : Plus Q e f e x u) (pow : Projective.exponent Q e u j t) :
    K x e t := by
  have p := g.1.spine
  have a := g.1.contact
  have sub := (g.member mj).mp ⟨mj,d,(degree_diagonal p a g.order two mj d).mpr diag,cell⟩
  exact sub x e t ((shift_column p a shift).mpr
    (((shear_arithmetic p a g.order).powers _ _ _).mpr pow))

/-- A non-self-adjoint point whose only possible unit-column label is
    the unit rules out every linear and quadratic branch simultaneously.
    The upper bound then fixes the whole table, even with no independent
    uniqueness requirement at the unit diagonal. -/
theorem contact_degree (g : DiagonalClosed (Links K) K e f o)
    (cap : joint_bound K e f o)
    (collision : ∃ x, Radial (Links K) e x ∧ (∀ z, K x e z → z=e) ∧
      ¬ Adjoint (Links K) e f x x) : ReturnsAt K e f o := by
  obtain ⟨x,rx,pin,free⟩ := collision
  have p := g.1.spine
  have op := Seed.moves p.incidence p.moves
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨v,shift⟩ := op.sum_exists p.origin re rx
  have no : ¬ Adjoint (Links K) e f v v :=
    fun fixed => free (norm_fixed_gap p (adjoint_unit p) fixed shift)
  obtain ⟨h,two⟩ := op.sum_exists p.origin re re
  obtain ⟨a,sq⟩ := p.product two.1 two.1
  obtain ⟨u,cu⟩ := p.product (product_axis sq) two.1
  have all {d : X} (cell : K e e d) : d=u := by
    rcases joint_cap_three g two sq cu (cap _ cell) with dh|da|du
    · subst d
      have ve := pin v (contact_degree_column g two cell (joint_degree_one p)
        (joint_one_power p two.1) shift (joint_one_power p shift.1))
      exact (no (ve.symm ▸ adjoint_unit p)).elim
    · subst d
      obtain ⟨b,vv⟩ := p.product shift.1 shift.1
      have be := pin b (contact_degree_column g two cell (second_point p two)
        (joint_degree_square p two sq) shift (joint_degree_square p two vv))
      rcases (ordered_heat_square_sign p g.order vv (p.unit_left re)).mp be with ve|opp
      · exact (no (ve.symm ▸ adjoint_unit p)).elim
      exact (no (norm_fixed_gap p (adjoint_unit p) (adjoint_zero p)
        (op.commute p.origin opp))).elim
    exact du
  obtain ⟨_,_,_,hit,_⟩ := g.1.path
  have pr := p.incidence.projective_times p.moves
  exact (calibration_return_iff g (joint_degree_one p) two (p.unit_form two)).mpr
    ⟨⟨u,all hit ▸ hit,a,(pr _ _ _).mpr sq,(pr _ _ _).mpr cu⟩,
      fun _ _ s t => (all s).trans (all t).symm⟩

#print axioms contact_degree_column
#print axioms contact_degree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
