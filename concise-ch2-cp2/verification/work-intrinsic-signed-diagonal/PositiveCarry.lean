import PositiveJoint

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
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

variable {L : X → X → X → Prop} {D : X → X → Prop}
variable {e' f' o' : X}

/-- All three entries, including the output, may change names.
    This implication uses only correspondence between the tables. -/
theorem positive_ladder_carry (c : Corresponds D K L) (ee : D e e') :
    positive_ladder K e → positive_ladder L e' := by
  intro h a b ab
  obtain ⟨x,xa⟩ := c.1.2 a
  obtain ⟨d,db⟩ := c.1.2 b
  obtain ⟨y,t,u,yy,tt,de⟩ := h x d ((c.2 xa xa db).mpr ab)
  obtain ⟨_,yy'⟩ := c.1.1 y
  obtain ⟨_,tt'⟩ := c.1.1 t
  obtain ⟨_,uu'⟩ := c.1.1 u
  exact ⟨_,_,_,(c.2 yy' yy' tt').mp yy,(c.2 tt' tt' uu').mp tt,(c.2 db ee uu').mp de⟩

theorem positive_four_carry (r : ReturnsAt K e f o) (s : ReturnsAt L e' f' o')
    (c : Corresponds D K L) : positive_four K e f o → positive_four L e' f' o' := by
  intro test
  obtain ⟨x,y,u,v,xy,yx,ne⟩ := positive_asymmetric r test
  obtain ⟨_,xx'⟩ := c.1.1 x
  obtain ⟨_,yy'⟩ := c.1.1 y
  obtain ⟨_,uu'⟩ := c.1.1 u
  obtain ⟨_,vv'⟩ := c.1.1 v
  refine positive_construct s ⟨_,_,_,_,(c.2 xx' yy' uu').mp xy,(c.2 yy' xx' vv').mp yx,?_⟩
  intro eq
  have back := (c.2 xx' yy' vv').mpr (eq ▸ (c.2 xx' yy' uu').mp xy)
  exact ne (datum_functional r.datum _ _ _ _ xy back)

theorem positive_const_carry (r : ReturnsAt K e f o) (s : ReturnsAt L e' f' o')
    (c : Corresponds D K L) : D e e' ∧ (positive_ladder K e ↔ positive_ladder L e') := by
  obtain ⟨_,toRow⟩ := c.1.1 o
  obtain ⟨_,ee⟩ := c.1.1 e
  have h := datum_functional s.datum _ _ _ _ (((c.rows toRow ee).mp r.1.1) o') (positive_column s _)
  obtain rfl := h
  exact ⟨ee,positive_ladder_carry c ee,positive_ladder_carry c.swap ee⟩

theorem positive_invariant (r : ReturnsAt K e f o) (s : ReturnsAt L e' f' o')
    (c : Corresponds D K L) : positive_joint K ↔ positive_joint L :=
  (positive_joint_iff r).trans ((and_congr
    (Iff.intro (positive_four_carry r s c) (positive_four_carry s r c.swap))
    (positive_const_carry r s c).2).trans (positive_joint_iff s).symm)

#print axioms positive_ladder_carry
#print axioms positive_four_carry
#print axioms positive_const_carry
#print axioms positive_invariant
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
