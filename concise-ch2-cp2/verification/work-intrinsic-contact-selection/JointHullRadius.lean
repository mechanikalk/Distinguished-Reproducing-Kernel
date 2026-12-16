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


open Positive ReversalAxis
variable {D M N U V : X → X → Prop}

open ScriptSign
variable {S : X → Prop}

/-- Radial closure of the first two bits is exactly the closed unit ball.
    The bound is on the original point, before any observation is iterated. -/
theorem joint_hull_radius (r : ReturnsAt K e f o)
    (xx : Projective.pairing (Links K) e x x a) :
    Range.Hull K (Growth.Stage K 1) x ↔ NormBelow (Links K) e f a e := by
  have he : Growth.Stage K 1 e := .inr ⟨o,o,r.spine.origin,r.spine.origin,r.1.1 o⟩
  have top (t : X) (ht : Growth.Stage K 1 t) : Range.Precedes K t e := by
    rcases (Range.first_bits r).mpr ht with z|⟨y,zy,out⟩
    · exact (Range.least r).mpr z e
    have eq := r.spine.pin zy
    subst y
    obtain rfl := datum_functional r.datum _ _ _ _ out (r.1.1 o)
    exact Range.reflexive r _
  exact (Range.principal r he top x).trans (Range.radius_iff r xx (r.spine.unit_pair (.inl rfl)))

/-- The linked motion and the polar contact jointly force the
    multiplier and the product of the squared radii. -/
theorem joint_hull_scale (r : ReturnsAt K e f o) (m : Partner K x y)
    (c : OppositeContact (Links K) x y)
    (xx : Projective.pairing (Links K) e x x a)
    (yy : Projective.pairing (Links K) e y y b) :
    ProjectiveScale (Links K) e b x y ∧ Times (Links K) e f b a e := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨_,_,mn,my⟩ := m
  obtain ⟨j,ej⟩ := mn.1.1 e
  have scale := (script_sign_linked_read r mn ej).2.2 _ _ my
  have xy := (pole_cross p anc x y).mp c
  obtain rfl := pair_unique p yy (scale_pairing_left p scale xy (p.unit_right scale.1))
  obtain ⟨_,tmp⟩ := p.product scale.1 xx.1
  have eq := pair_unique p (scale_pairing_left p scale xx tmp) (exterior_unit_flip p xy)
  exact ⟨scale,eq ▸ tmp⟩

/-- A nonzero point always has its reciprocal polar contact, even
    when it has not been compared with the unit. -/
theorem joint_hull_polar (r : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x) :
    ∃ y, Partner K x y ∧ OppositeContact (Links K) x y := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨_,_,xx,_⟩ := pair_value p x x
  obtain ⟨_,rk,nk,_,kn,_⟩ := p.two_sided_inverse xx.1 ((diagonal_live p xx).mp nx)
  obtain ⟨N,links⟩ := script_sign_linked_scale r rk nk
  obtain ⟨y,sc⟩ := links.1.1 x
  exact ⟨y,⟨_,N,links,sc⟩,(pole_cross p anc x y).mpr
    (exterior_unit_flip p (scale_pairing_left p sc xx kn))⟩

theorem joint_hull_back (r : ReturnsAt K e f o) (m : Partner K x y)
    (c : OppositeContact (Links K) x y) :
    Partner K y x ∧ OppositeContact (Links K) y x := by
  obtain ⟨p,anc,_⟩ := geometry r
  exact ⟨pair_back m,(pole_cross p anc y x).mpr
    (exterior_unit_flip p ((pole_cross p anc x y).mp c))⟩

#print axioms joint_hull_radius
#print axioms joint_hull_scale
#print axioms joint_hull_polar
#print axioms joint_hull_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
