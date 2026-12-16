import ReturnDiagonalRecord
import ReturnDiagonalModels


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
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {n s : X}

/-- The factorization n = m (1+b) follows from b = 1 + m and b² = 1 + n. -/
theorem ca_factor (p : Spine Q e f o) (en : Plus Q e f e n h)
    (em : Plus Q e f e m b) (bb : Times Q e f b b h)
    (eb : Plus Q e f e b s) : Times Q e f m s n := by
  have op := Seed.moves p.incidence p.moves
  have rm := ((p.incidence.projective_plus p.moves _ _ _).mpr em).2.1
  obtain ⟨_,mb⟩ := p.product rm em.1
  have step := p.right_dist em (p.unit_left em.1) mb bb
  obtain ⟨_,sum⟩ := op.sum_exists p.origin rm (product_axis mb)
  have eq := op.cancel p.origin (add_chain p em sum step) en
  obtain ⟨_,ms⟩ := p.product rm eb.1
  exact ((op.single p.origin (p.left_dist eb (p.unit_right rm) mb ms) sum).trans eq) ▸ ms

/-- At a live endpoint the first coordinate a satisfies a x† = m.
    The remaining squared radius is b times the norm of a. -/
theorem ca_radius (p : Spine Q e f o) (ab : Abelian Q e f)
    (en : Plus Q e f e n h) (em : Plus Q e f e m b) (bb : Times Q e f b b h)
    (sm : SquareValue Q e f m) (sb : SquareValue Q e f b)
    (nx : ¬ Origin Q x) (xf : Adjoint Q e f x z) (xz : Times Q e f x z n) :
    ∃ a u l k, Adjoint Q e f a u ∧ Times Q e f a z m ∧ Times Q e f a u l ∧
      SquareValue Q e f k ∧ ¬ Origin Q k ∧ Plus Q e f l k m := by
  have op := Seed.moves p.incidence p.moves
  have fm := norm_square_fixed p sm
  have nn := p.product_nonzero nx (xf.live p nx) xz
  obtain ⟨s,eb⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) em.1
  have ms := ca_factor p en em bb eb
  have nm := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr ms) nn).1
  have nb := norm_sum_live p (unit_square p) sm p.unit em
  obtain ⟨a,ra,az,_⟩ := p.divide_right xf.1 (xf.live p nx) fm.1
  have na := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr az) nm).1
  obtain ⟨u,au⟩ := adjoint_exists p ra
  obtain ⟨_,xu⟩ := p.product xf.radial au.1
  obtain rfl := adjoint_unique p (au.product p (xf.reverse p) az xu) fm
  obtain ⟨l,al⟩ := p.product ra au.1
  have sl : SquareValue Q e f l := ⟨a,u,au,al⟩
  have nl := p.product_nonzero na (au.live p na) al
  obtain ⟨k,lb⟩ := p.product (product_axis al) em.1
  obtain ⟨_,mm⟩ := p.product fm.1 fm.1
  have ln := product_rectangle p ab al (ab xz) az (ab xu) mm
  obtain ⟨_,ls⟩ := p.product (product_axis al) eb.1
  have eq := p.cancel_right nm (p.associate ls (ab ms) ln) mm
  exact ⟨a,u,l,k,au,az,al,square_product p (unit_central ab) sl sb lb,p.product_nonzero nl nb lb,
    eq ▸ p.left_dist eb (p.unit_right (product_axis al)) lb ls⟩

#print axioms ca_factor
#print axioms ca_radius
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
