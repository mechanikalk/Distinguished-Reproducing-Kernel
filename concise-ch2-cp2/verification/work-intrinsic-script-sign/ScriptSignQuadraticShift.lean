import ScriptSignPolar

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

/-- Expanding (h+x)² with 2h=b gives (x²+bx)+h². -/
theorem script_sign_quadratic_expand (p : Spine Q e f o) (ab : Abelian Q e f)
    (hh : Plus Q e f h h b) (hs : Times Q e f h h s) (hx : Plus Q e f h x z)
    (xx : Times Q e f x x i) (bx : Times Q e f b x j) (ij : Plus Q e f i j k)
    (zz : Times Q e f z z q) : Plus Q e f k s q := by
  have op := Seed.moves p.incidence p.moves
  have rx := (product_axes xx).1
  have rh := (product_axes hs).1
  obtain ⟨_,mul⟩ := p.product rh rx
  obtain ⟨_,zx⟩ := p.product hx.1 rx
  obtain ⟨_,zh⟩ := p.product hx.1 rh
  have dbl := p.right_dist hh mul mul bx
  have A := op.commute p.origin (p.right_dist hx mul xx zx)
  have B := op.commute p.origin (p.right_dist hx hs (ab mul) zh)
  have C := op.commute p.origin (p.left_dist hx zh zx zz)
  have mid := p.plus_medial A (op.commute p.origin (op.plus_zero (product_axis mul) p.origin))
    (op.plus_zero (product_axis xx) p.origin) dbl ij
  exact p.plus_medial mid (op.commute p.origin (op.plus_zero (product_axis hs) p.origin))
    (op.plus_zero (product_axis zx) p.origin) B C

/-- Completing the square translates the original equation to
    (h+x)² = g+s, where 2h=b, c+g=0 and h²=s. -/
theorem script_sign_quadratic_shift (p : Spine Q e f o) (ab : Abelian Q e f)
    (hh : Plus Q e f h h b) (hs : Times Q e f h h s)
    (cg : Plus Q e f c g o) (gs : Plus Q e f g s d) (hx : Plus Q e f h x z) :
    (∃ i j k, Times Q e f x x i ∧ Times Q e f b x j ∧ Plus Q e f i j k ∧ Plus Q e f k c o) ↔
      Times Q e f z z d := by
  have op := Seed.moves p.incidence p.moves
  constructor
  · rintro ⟨i,j,k,xx,bx,ij,kc⟩
    obtain rfl := op.cancel p.origin cg (op.commute p.origin kc)
    obtain ⟨_,zz⟩ := p.product hx.1 hx.1
    have sum := script_sign_quadratic_expand p ab hh hs hx xx bx ij zz
    exact op.single p.origin sum gs ▸ zz
  intro zz
  have rx := ((p.incidence.projective_plus p.moves _ _ _).mpr hx).2.1
  obtain ⟨i,xx⟩ := p.product rx rx
  obtain ⟨j,bx⟩ := p.product hh.1 rx
  obtain ⟨k,ij⟩ := op.sum_exists p.origin (product_axis xx) (product_axis bx)
  have sum := script_sign_quadratic_expand p ab hh hs hx xx bx ij zz
  have eq := op.cancel p.origin (op.commute p.origin gs) (op.commute p.origin sum)
  exact ⟨i,j,k,xx,bx,ij,eq ▸ op.commute p.origin cg⟩

#print axioms script_sign_quadratic_expand
#print axioms script_sign_quadratic_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
