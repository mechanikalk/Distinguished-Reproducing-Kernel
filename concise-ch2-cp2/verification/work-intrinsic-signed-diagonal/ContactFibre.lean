import ContactSelect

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

open Positive ScriptSign

/-- On a returned table a live point on this fibre must move under adjunction. -/
theorem contact_moved (r : ReturnsAt K e f o) (rx : Radial (Links K) e x)
    (nx : x≠o) (ke : K x e e) : ¬ Adjoint (Links K) e f x x := by
  intro fixed
  have p := r.spine
  have h := p.unit_pair rx
  have ortho := (unit_iff_perp r (x:=x) (y:=e) (by
    intro a xa
    obtain rfl := pair_unique p h xa
    exact line_pair p (.inl rfl) fixed (p.unit_left rx))).mp ke
  exact nx (pair_unique p h ortho)

/-- Transpose of the entire table carries one live axis preimage
    of the unit to a different one. -/
theorem contact_conjugate (r : ReturnsAt K e f o) (rx : Radial (Links K) e x)
    (nx : x≠o) (ke : K x e e) :
    ∃ y, Radial (Links K) e y ∧ y≠o ∧ x≠y ∧ K y e e ∧ Adjoint (Links K) e f x y := by
  obtain ⟨p,_,_,ag⟩ := geometry r
  obtain ⟨y,xy⟩ := adjoint_exists p rx
  have live : y≠o := by
    rintro rfl
    exact nx (adjoint_unique p (xy.reverse p) (adjoint_zero p))
  have ne : x≠y := fun eq => contact_moved r rx nx ke (eq.symm ▸ xy)
  obtain ⟨v,_,val,_⟩ := compact_value p e x
  have ex := (ag _ _ _).mpr val
  have eq := adjoint_unique p (Cycle.flip r ke ex) (adjoint_unit p)
  exact ⟨y,xy.1,live,ne,Range.copy_entry r (eq ▸ ex : K e x e)
    (line_pair p (.inl rfl) xy (p.unit_left xy.1)) (p.unit_pair xy.1),xy⟩

/-- The unit fibre contains two distinct non-origin axis points.
    Each branch of a multivalued expansion must account for both. -/
theorem contact_fibre_return (g : DiagonalClosed (Links K) K e f o)
    (cap : joint_bound K e f o)
    (pair : ∃ x y, Radial (Links K) e x ∧ Radial (Links K) e y ∧
      x≠o ∧ y≠o ∧ x≠y ∧ (∀ z, K x e z → z=e) ∧ (∀ z, K y e z → z=e)) :
    ReturnsAt K e f o := by
  obtain ⟨x,y,rx,ry,nx,ny,ne,px,py⟩ := pair
  have p := g.1.spine
  have op := Seed.moves p.incidence p.moves
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨v,shift⟩ := op.sum_exists p.origin re rx
  obtain ⟨w,next⟩ := op.sum_exists p.origin re ry
  have nv : v≠e := fun eq => nx (op.cancel p.origin (eq ▸ shift) (op.plus_zero re p.origin))
  have nw : w≠e := fun eq => ny (op.cancel p.origin (eq ▸ next) (op.plus_zero re p.origin))
  obtain ⟨h,two⟩ := op.sum_exists p.origin re re
  obtain ⟨a,sq⟩ := p.product two.1 two.1
  obtain ⟨u,cu⟩ := p.product (product_axis sq) two.1
  have all {d : X} (cell : K e e d) : d=u := by
    rcases joint_cap_three g two sq cu (cap _ cell) with dh|da|du
    · subst d
      exact (nv (px _ (contact_degree_column g two cell (joint_degree_one p)
        (joint_one_power p two.1) shift (joint_one_power p shift.1)))).elim
    · subst d
      have neg {x v : X} (s : Plus (Links K) e f e x v)
          (pin : ∀ z, K x e z → z=e) (n : v≠e) : Plus (Links K) e f v e o := by
        obtain ⟨b,vv⟩ := p.product s.1 s.1
        have be := pin b (contact_degree_column g two cell (second_point p two)
          (joint_degree_square p two sq) s (joint_degree_square p two vv))
        exact ((ordered_heat_square_sign p g.order vv (p.unit_left re)).mp be).resolve_left n
      have eq := op.cancel p.origin (op.commute p.origin (neg shift px nv))
        (op.commute p.origin (neg next py nw))
      exact (ne (op.cancel p.origin (eq ▸ shift) next)).elim
    exact du
  obtain ⟨_,_,_,hit,_⟩ := g.1.path
  have pr := p.incidence.projective_times p.moves
  exact (calibration_return_iff g (joint_degree_one p) two (p.unit_form two)).mpr
    ⟨⟨u,all hit ▸ hit,a,(pr _ _ _).mpr sq,(pr _ _ _).mpr cu⟩,
      fun _ _ s t => (all s).trans (all t).symm⟩

#print axioms contact_moved
#print axioms contact_conjugate
#print axioms contact_fibre_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
