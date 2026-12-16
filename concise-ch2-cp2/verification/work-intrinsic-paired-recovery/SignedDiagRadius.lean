import ContactCentre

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
open ReversalAxis
variable {D : X → X → Prop}

/-- A square root of a represented norm is automatically self-adjoint. -/
theorem sd_radius_fixed (p : Spine Q e f o) (ab : Abelian Q e f)
    (sa : SquareValue Q e f a) (xx : Times Q e f x x a) : Adjoint Q e f x x := by
  have fa := norm_square_fixed p sa
  obtain ⟨_,aa⟩ := p.product fa.1 fa.1
  obtain ⟨y,t,xy,xt,tt⟩ := script_sign_norm_product p ab xx fa aa
  have eq := ordered_heat_root_unique p ab ⟨_,_,xy,xt⟩ sa tt aa
  rcases p.split xy.radial with zero|live
  · obtain rfl := p.pin zero
    exact adjoint_zero p
  have yx := p.cancel_right live (ab (eq ▸ xt : Times Q e f x y a)) xx
  exact yx ▸ xy

/-- The radii u = 1/(1+a) and v = a/(1+a) are norms with u+v=1.
    A root in each complementary position gives a fixed root of a. -/
theorem sd_radius_ratio (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (roots : ∀ n d, SquareValue Q e f n → Plus Q e f n d e → ∃ y, Times Q e f y y d) :
    FixedRoots Q e f := by
  intro a sa
  have op := Seed.moves p.incidence p.moves
  have ra := (norm_square_fixed p sa).1
  obtain ⟨h,sum⟩ := op.sum_exists p.origin (show Radial Q e e from .inl rfl) ra
  have sh := square_sum p anc (unit_square p) sa sum
  have nh := norm_sum_live p (unit_square p) sa p.unit sum
  obtain ⟨u,ru,nu,hu,_,_⟩ := p.two_sided_inverse sum.1 nh
  have su := square_inverse p (unit_central ab) sh hu
  obtain ⟨v,av⟩ := p.product ra ru
  have sv := square_product p (unit_central ab) sa su av
  have uv := p.right_dist sum (p.unit_left ru) av hu
  obtain ⟨y,yy⟩ := roots u v su uv
  obtain ⟨x,xx⟩ := roots v u sv (op.commute p.origin uv)
  exact root_ratio p ab av nu (sd_radius_fixed p ab sv yy) yy (sd_radius_fixed p ab su xx) xx

/-- The hyperbolic gap at radius two is minus one. -/
theorem sd_radius_cycle (r : ReturnsAt K e f o)
    (roots : ∀ n d, SquareValue (Links K) e f n → Plus (Links K) e f n d e →
      ∃ y, Times (Links K) e f y y d) : ordered_cycle K := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨h,two⟩ := op.sum_exists p.origin re re
  obtain ⟨m,hm⟩ := op.solve p.origin two.1 re
  obtain ⟨z,em⟩ := op.sum_exists p.origin re ((p.incidence.projective_plus p.moves _ _ _).mpr hm).2.1
  have zo := op.cancel p.origin (add_chain p two em hm) (op.plus_zero re p.origin)
  have neg : Plus (Links K) e f e m o := zo ▸ em
  obtain ⟨i,ii⟩ := roots h m (square_sum p anc (unit_square p) (unit_square p) two) hm
  obtain ⟨j,ij,unit⟩ := script_sign_unit_root p ab ii (antipode_unit p neg)
  have jm := ab (p.associate ii unit (p.unit_right ij.radial))
  have sg := op.commute p.origin (p.left_dist neg (p.unit_right ij.1) jm (p.times_zero_right ij.1))
  exact (ordered_cycle_iff r).mpr ((Cycle.roots r).mp
    ⟨i,j,(Cycle.output_iff r).mpr ⟨ij,unit,sg⟩⟩)

/-- The same test decides which side of the unit contains every point. -/
theorem sd_radius_coverage (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (roots : ∀ n d, SquareValue Q e f n → Plus Q e f n d e → ∃ y, Times Q e f y y d) :
    UnitCoverage Q := by
  intro v
  obtain ⟨n,rn,vv,_⟩ := pair_value p v v
  have re : Radial Q e e := .inl rfl
  rcases axis_split p rn re with eq|ne
  · exact .inr (.inl ((unit_boundary p anc vv).mpr eq))
  have sn := diagonal_square p anc vv
  obtain ⟨a,gap⟩ := (Seed.moves p.incidence p.moves).solve p.origin rn re
  obtain ⟨y,yy⟩ := roots n a sn gap
  have fa := norm_fixed_gap p (norm_square_fixed p sn) (adjoint_unit p) gap
  rcases (positive_coverage_gap p gap).mpr (script_sign_fixed_root p ab yy fa) with le|ge
  · exact .inl ((unit_less p anc vv).mpr ⟨le,ne⟩)
  exact .inr (.inr ((unit_greater p anc ab vv).mpr ⟨ge,ne⟩))

theorem sd_radius_history (r : ReturnsAt K e f o) :
    script_sign_history K ↔
    ∀ n d, SquareValue (Links K) e f n → Plus (Links K) e f n d e →
      ∃ y, Times (Links K) e f y y d := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  apply (script_sign_history_iff r).trans
  constructor
  · intro j n d _ gap
    exact script_sign_all_squares r j d ((p.incidence.projective_plus p.moves _ _ _).mpr gap).2.1
  intro h
  exact (positive_coverage_iff r).mpr
    ⟨(ordered_expansion r).mpr ⟨sd_radius_ratio p anc ab h,(ordered_cycle_iff r).mp
      (sd_radius_cycle r h)⟩,sd_radius_coverage p anc ab h⟩

#print axioms sd_radius_fixed
#print axioms sd_radius_ratio
#print axioms sd_radius_cycle
#print axioms sd_radius_coverage
#print axioms sd_radius_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
