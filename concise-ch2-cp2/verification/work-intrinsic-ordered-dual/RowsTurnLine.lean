import RowsTurnOperator

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowsTurn
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
open Release RayCycle
open NativeIncidenceDiagram (Area)

variable {X : Type} {K : X → X → X → Prop} {e f o : X}
variable {D H T : X → X → Prop}
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {r s m n l g : X}

/-- Once a row x is fixed, all rows y with zero signed area
    are perpendicular to a single recovered normal. -/
theorem rows_turn_normal (p : Spine Q e f o) (ab : Abelian Q e f)
    (nx : ¬ Origin Q x) :
    ∃ z, ¬ Origin Q z ∧ Projective.pairing Q e x z o ∧
      ∀ y, Area Q e f x y o → Projective.pairing Q e y z o := by
  have op := Seed.moves p.incidence p.moves
  have ro : Radial Q e o := zero_axis p.origin
  obtain ⟨a,b,gx⟩ := p.cover x
  obtain ⟨k,bk⟩ := op.solve p.origin gx.2.1 ro
  have rk := ((p.incidence.projective_plus p.moves _ _ _).mpr bk).2.1
  obtain ⟨m,km⟩ := adjoint_exists p rk
  obtain ⟨n,an⟩ := adjoint_exists p gx.1
  obtain ⟨z,gz⟩ := p.incidence.make p.moves km.1 an.1
  have nz : ¬ Origin Q z := by
    intro oz
    obtain rfl := p.pin oz
    obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gz (p.row_zero ro) (fun _ => Iff.rfl)
    obtain rfl := adjoint_unique p (km.reverse p) (adjoint_zero p)
    obtain rfl := adjoint_unique p (an.reverse p) (adjoint_zero p)
    obtain rfl := op.cancel p.origin (op.commute p.origin bk) (op.plus_zero ro p.origin)
    exact nx ((p.axis ro (p.labels gx (p.row_zero ro))).symm ▸ p.origin)
  have test (y : X) (ar : Area Q e f x y o) : Projective.pairing Q e y z o := by
    obtain ⟨c,d,gy⟩ := p.cover y
    obtain ⟨_,ad⟩ := p.product gx.1 gy.2.1
    obtain ⟨_,bc⟩ := p.product gx.2.1 gy.1
    obtain ⟨_,ck⟩ := p.product gy.1 rk
    have diff := (area_by_columns p gx gy ad bc o).mp ar
    obtain rfl := op.single p.origin diff (op.plus_zero (product_axis bc) p.origin)
    exact pair_grid p gy gz (km.reverse p) (an.reverse p) ck (ab ad)
      (op.commute p.origin (p.left_dist bk (ab bc) ck (p.times_zero_right gy.1)))
  obtain ⟨_,prod⟩ := p.product gx.1 gx.2.1
  exact ⟨z,nz,test x ((area_by_columns p gx gx prod (ab prod) o).mpr
    (op.plus_zero (product_axis prod) p.origin)),test⟩

/-- Zero signed area detects the same ray on the recovered grid.
    No decision between the coordinates of the first row is needed. -/
theorem rows_turn_zero_iff (p : Spine Q e f o) (ab : Abelian Q e f)
    (nx : ¬ Origin Q x) : Area Q e f x y o ↔ ∃ i, ProjectiveScale Q e i x y := by
  constructor
  · intro ar
    obtain ⟨z,nz,xz,test⟩ := rows_turn_normal p ab nx
    exact along_scale p nx (p.common_silent nz nx (axes_probe p nz (pair_zero_left p z) xz)
      (axes_probe p nz (pair_zero_left p z) (test y ar)))
  rintro ⟨i,sc⟩
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,prod⟩ := p.product gx.1 gx.2.1
  have xx := (area_by_columns p gx gx prod (ab prod) o).mpr
    ((Seed.moves p.incidence p.moves).plus_zero (product_axis prod) p.origin)
  have ro : Radial Q e o := zero_axis p.origin
  exact area_scale_second p ab xx sc ((p.incidence.projective_scale p.moves _ _ _).mpr
    ⟨sc.1,_,_,_,_,p.row_zero ro,p.times_zero_right sc.1,p.times_zero_right sc.1,p.row_zero ro⟩)

/-- For consecutive pairs with third point equal to minus the
    first, their oriented areas agree before invoking any transport. -/
theorem rows_turn_consecutive (p : Spine Q e f o) (ab : Abelian Q e f)
    (xz : IntrinsicSum Q x z o) (y t : X) : Area Q e f x y t ↔ Area Q e f y z t := by
  obtain ⟨a,b,gx⟩ := p.cover x
  obtain ⟨c,d,gy⟩ := p.cover y
  obtain ⟨i,j,gz⟩ := p.cover z
  obtain ⟨ai,bj⟩ := negate_coords p gx gz xz
  obtain ⟨_,ad⟩ := p.product gx.1 gy.2.1
  obtain ⟨_,bc⟩ := p.product gx.2.1 gy.1
  obtain ⟨_,cj⟩ := p.product gy.1 gz.2.1
  obtain ⟨_,di⟩ := p.product gy.2.1 gz.1
  have left := p.left_dist ai (ab ad) di (p.times_zero_right gy.2.1)
  have right := p.left_dist bj (ab bc) cj (p.times_zero_right gy.1)
  exact (area_by_columns p gx gy ad bc t).trans
    ((rows_turn_difference p left right).trans (area_by_columns p gy gz cj di t).symm)

/-- A reversed sign on just these two consecutive pairs implies
    alignment, even for an arbitrary live first point. -/
theorem rows_turn_reverse_line (p : Spine Q e f o) (ab : Abelian Q e f)
    (nx : ¬ Origin Q x) (xz : IntrinsicSum Q x z o)
    (xy : Area Q e f x y t) (yz : Area Q e f y z w) (neg : Plus Q e f t w o) :
    ∃ i, ProjectiveScale Q e i x y := by
  obtain rfl := area_single p ((rows_turn_consecutive p ab xz y t).mp xy) yz
  obtain rfl := p.pin (p.double_zero ⟨o,p.origin,neg⟩)
  exact (rows_turn_zero_iff p ab nx).mp xy

#print axioms rows_turn_normal
#print axioms rows_turn_zero_iff
#print axioms rows_turn_consecutive
#print axioms rows_turn_reverse_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowsTurn
