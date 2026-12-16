import ScriptSignQuadraticShift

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
open Positive
variable {s g q : X}

/-- Viète's product relation follows from one equation and the sum
    relation, also when the two roots coincide. -/
theorem script_sign_quadratic_product (p : Spine Q e f o) (ab : Abelian Q e f)
    (uv : Plus Q e f u v t) (bt : Plus Q e f b t o)
    (root : ∃ i j k, Times Q e f u u i ∧ Times Q e f b u j ∧
      Plus Q e f i j k ∧ Plus Q e f k c o) :
    Times Q e f u v c := by
  obtain ⟨i,j,k,uu,bu,ij,kc⟩ := root
  have op := Seed.moves p.incidence p.moves
  have ru := (product_axes uu).1
  obtain ⟨l,prod⟩ := p.product ru ((p.incidence.projective_plus p.moves _ _ _).mpr uv).2.1
  obtain ⟨_,tu⟩ := p.product uv.1 ru
  have il := p.right_dist uv uu (ab prod) tu
  have endsum := p.right_dist bt bu tu (p.times_zero_left ru)
  obtain ⟨_,kl⟩ := op.sum_exists p.origin ij.1 (product_axis prod)
  have eq := p.plus_assoc (op.commute p.origin ij) il kl endsum
  exact op.cancel p.origin (eq ▸ kl) kc ▸ prod

/-- For arbitrary axial coefficients, both roots of x²+bx+c=0
    are realized. They sum to −b and multiply to c. -/
theorem script_sign_quadratic_vieta (r : ReturnsAt K e f o) (joint : positive_joint K)
    (b c : X) (rb : Radial (Links K) e b) (rc : Radial (Links K) e c) :
    let Q := Links K
    ∃ u v t, Radial Q e u ∧ Radial Q e v ∧ Plus Q e f u v t ∧ Plus Q e f b t o ∧
      Times Q e f u v c ∧ ∀ x, (∃ i j k, Times Q e f x x i ∧ Times Q e f b x j ∧
        Plus Q e f i j k ∧ Plus Q e f k c o) ↔ x=u ∨ x=v := by
  intro Q
  obtain ⟨p,_,ab,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨two,dbl⟩ := op.sum_exists p.origin re re
  have nt : ¬ Origin Q two := fun zero => p.unit (p.double_zero ⟨two,zero,dbl⟩)
  obtain ⟨h,rh,ht,_⟩ := p.divide_right dbl.1 nt rb
  have hh := p.left_dist dbl (p.unit_right rh) (p.unit_right rh) ht
  obtain ⟨s,hs⟩ := p.product rh rh
  obtain ⟨g,cg⟩ := op.solve p.origin rc (zero_axis p.origin)
  have add := p.incidence.projective_plus p.moves
  obtain ⟨d,gs⟩ := op.sum_exists p.origin ((add _ _ _).mpr cg).2.1 (product_axis hs)
  obtain ⟨m,mm⟩ := script_sign_all_squares r joint d gs.1
  have rm := (product_axes mm).1
  obtain ⟨n,mn⟩ := op.solve p.origin rm (zero_axis p.origin)
  have rn := ((add _ _ _).mpr mn).2.1
  obtain ⟨_,nn⟩ := p.product rn rn
  obtain rfl := (ordered_heat_square_sign p ab nn mm).mpr (.inr (op.commute p.origin mn))
  obtain ⟨u,hu⟩ := op.solve p.origin rh rm
  obtain ⟨v,hv⟩ := op.solve p.origin rh rn
  have ru := ((add _ _ _).mpr hu).2.1
  have rv := ((add _ _ _).mpr hv).2.1
  obtain ⟨t,uv⟩ := op.sum_exists p.origin ru rv
  have bt := p.plus_medial hh uv hu hv mn
  have left := (script_sign_quadratic_shift p ab hh hs cg gs hu).mpr mm
  have right := (script_sign_quadratic_shift p ab hh hs cg gs hv).mpr nn
  refine ⟨u,v,t,ru,rv,uv,bt,script_sign_quadratic_product p ab uv bt left,?_⟩
  intro x
  constructor
  · intro root
    have rx : Radial Q e x := by
      obtain ⟨_,_,_,xx,_⟩ := root
      exact (product_axes xx).1
    obtain ⟨z,hx⟩ := op.sum_exists p.origin rh rx
    have zz := (script_sign_quadratic_shift p ab hh hs cg gs hx).mp root
    rcases (ordered_heat_square_sign p ab mm zz).mp rfl with mz|mz
    · exact .inl (op.cancel p.origin hx (mz ▸ hu))
    exact .inr (op.cancel p.origin hx (op.cancel p.origin mn mz ▸ hv))
  rintro (rfl|rfl)
  · exact left
  exact right

theorem script_sign_quadratic (r : ReturnsAt K e f o) (joint : positive_joint K)
    (b c : X) (rb : Radial (Links K) e b) (rc : Radial (Links K) e c) :
    let Q := Links K
    ∃ u v, Radial Q e u ∧ Radial Q e v ∧
      ∀ x, (∃ i j k, Times Q e f x x i ∧ Times Q e f b x j ∧ Plus Q e f i j k ∧
        Plus Q e f k c o) ↔ x=u ∨ x=v := by
  obtain ⟨u,v,_,ru,rv,_,_,_,roots⟩ := script_sign_quadratic_vieta r joint b c rb rc
  exact ⟨u,v,ru,rv,roots⟩

#print axioms script_sign_quadratic_product
#print axioms script_sign_quadratic_vieta
#print axioms script_sign_quadratic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
