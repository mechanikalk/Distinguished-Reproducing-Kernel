import ContactFibre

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

open ScriptSign Positive
variable {L : X → X → X → Prop}

/-- Two live inputs on the same line reproduce the whole unit cell.
    This tests actual labels, and permits other cells to be multivalued. -/
def contact_candidate (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X) :=
  DiagonalClosed Q K e f o ∧
    ∃ x y, Radial Q e x ∧ Radial Q e y ∧
      x≠o ∧ y≠o ∧ x≠y ∧ (∀ z, K x e z ↔ z=e) ∧ (∀ z, K y e z ↔ z=e)

/-- Every admissible output dominates the third doubling, for every
    candidate. No upper bound or termination index occurs in the input. -/
theorem contact_lower (candidate : contact_candidate Q K e f o)
    (two : Plus Q e f e e h) (sq : Times Q e f h h a) (cu : Times Q e f a h u)
    (cell : K e e d) : NormBelow Q e f u d := by
  obtain ⟨g,hpair⟩ := candidate
  obtain ⟨x,y,rx,ry,nx,ny,ne,px,py⟩ := hpair
  have p := g.1.spine
  have op := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨v,shift⟩ := op.sum_exists p.origin re rx
  obtain ⟨w,next⟩ := op.sum_exists p.origin re ry
  have nv : v≠e := fun eq => nx (op.cancel p.origin (eq ▸ shift) (op.plus_zero re p.origin))
  have nw : w≠e := fun eq => ny (op.cancel p.origin (eq ▸ next) (op.plus_zero re p.origin))
  have four := p.left_dist two (p.unit_right two.1) (p.unit_right two.1) sq
  have eight := p.left_dist two (p.unit_right four.1) (p.unit_right four.1) cu
  obtain ⟨j,mj,diag,_⟩ := g.degree_at cell
  have pow := (degree_diagonal p g.1.contact g.order two mj d).mp diag
  have lower : NormBelow Q e f u d := by
    rcases (joint_degree_ladder p g.1.contact two four eight pow).2 with de|dh|da|du
    · subst d
      have zz : Projective.exponent Q e h o e := ⟨two.1,.zero p.origin⟩
      have jo := successor_factor_injective p g.1.contact (joint_degree_one p) two pow zz
      obtain ⟨_,mark,inc⟩ := mj
      exact (no_return p g.1.contact mark inc (jo.symm ▸ p.origin)).elim
    · subst d
      exact (nv ((px _).mp (contact_degree_column g two cell (joint_degree_one p)
        (joint_one_power p two.1) shift (joint_one_power p shift.1)))).elim
    · subst d
      have neg {x v : X} (s : Plus Q e f e x v)
          (pin : ∀ z, K x e z → z=e) (n : v≠e) : Plus Q e f v e o := by
        obtain ⟨b,vv⟩ := p.product s.1 s.1
        have be := pin b (contact_degree_column g two cell (second_point p two)
          (joint_degree_square p two sq) s (joint_degree_square p two vv))
        exact ((ordered_heat_square_sign p g.order vv (p.unit_left re)).mp be).resolve_left n
      have eq := op.cancel p.origin (op.commute p.origin (neg shift (fun z => (px z).mp) nv))
        (op.commute p.origin (neg next (fun z => (py z).mp) nw))
      exact (ne (op.cancel p.origin (eq ▸ shift) next)).elim
    exact du
  exact lower

theorem contact_candidate_of_history (r : ReturnsAt K e f o)
    (hist : script_sign_history K) (eq : Equivalent Q (Links K)) :
    contact_candidate Q K e f o := by
  obtain ⟨x,rx,ke,free⟩ := contact_collision_of_history r hist
  have nx : x≠o := by
    rintro rfl
    exact free (adjoint_zero r.spine)
  obtain ⟨y,ry,ny,ne,ye,_⟩ := contact_conjugate r rx nx ke
  have d := move_tests r.source.diagonal.tests eq.reverse
  have ag := (renew_unique d r.datum (fun i j => (eq i j).trans (datum_links r.datum i j))).2
  have g := (survey_change (renew_output d).1 (fun i j k => (ag i j k).symm)).diagonal_closed
  exact ⟨g,x,y,(eq.radial e x).mpr rx,(eq.radial e y).mpr ry,nx,ny,ne,
    fun z => ⟨fun c => datum_functional r.datum _ _ _ _ c ke,fun h => h.symm ▸ ke⟩,
    fun z => ⟨fun c => datum_functional r.datum _ _ _ _ c ye,fun h => h.symm ▸ ye⟩⟩

/-- The marked label in a return attains the common lower bound. -/
theorem contact_minimum (r : ReturnsAt K e f o) (eq : Equivalent Q (Links K))
    (alt : contact_candidate Q L e f o) (dd : K e e d) (tt : L e e t) :
    NormBelow Q e f d t := by
  have p := alt.1.1.spine
  obtain ⟨h,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial Q e e from .inl rfl) (.inl rfl)
  obtain ⟨a,sq⟩ := p.product two.1 two.1
  obtain ⟨u,cu⟩ := p.product (product_axis sq) two.1
  have m := p.incidence.projective_times p.moves
  have cell := (exact_graph r eq e e u).mpr
    ⟨h,p.unit_form two,a,(m _ _ _).mpr sq,(m _ _ _).mpr cu⟩
  exact (datum_functional r.datum _ _ _ _ cell dd) ▸ contact_lower alt two sq cu tt

#print axioms contact_candidate
#print axioms contact_lower
#print axioms contact_candidate_of_history
#print axioms contact_minimum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
