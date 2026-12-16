import RayTransport

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}

open NativeIncidencePlane (Same)
open Release
variable {r₁ r₂ q s : X}


/-- The cubic loses no information on self-adjoint entries.
    Reflect the squared magnitudes, then cancel the common square. -/
theorem fixed_cubic (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (fa : Adjoint Q e f a a) (fb : Adjoint Q e f b b)
    (ca : Cube Q e a d) (cb : Cube Q e b d) : a=b := by
  have mul := p.incidence.projective_times p.moves
  obtain ⟨m,aa,ma⟩ := ca
  obtain ⟨n,bb,nb⟩ := cb
  have aam := (mul _ _ _).mp aa
  have bbn := (mul _ _ _).mp bb
  have mad := (mul _ _ _).mp ma
  have nbd := (mul _ _ _).mp nb
  rcases p.split (product_axis mad) with zd|nd
  · have za : Origin Q a := by
      rcases p.split fa.radial with h|h
      · exact h
      exact (p.product_nonzero (p.product_nonzero h h aam) h mad zd).elim
    have zb : Origin Q b := by
      rcases p.split fb.radial with h|h
      · exact h
      exact (p.product_nonzero (p.product_nonzero h h bbn) h nbd zd).elim
    exact (p.pin za).trans (p.pin zb).symm
  have nm := (live_factors p ma nd).1
  have nn := (live_factors p nb nd).1
  obtain ⟨t,dd⟩ := p.product (product_axis mad) (product_axis mad)
  have sm : SquareValue Q e f m := ⟨a,a,fa,aam⟩
  have sn : SquareValue Q e f n := ⟨b,b,fb,bbn⟩
  have cm := Range.cube_pair p ab (show Cube Q e a d from ⟨m,aa,ma⟩)
    (show Cube Q e a d from ⟨m,aa,ma⟩) aam dd
  have cn := Range.cube_pair p ab (show Cube Q e b d from ⟨n,bb,nb⟩)
    (show Cube Q e b d from ⟨n,bb,nb⟩) bbn dd
  have le := norm_refl p (product_axis dd)
  obtain rfl := norm_antisymm p ((Range.cube_order p anc ab sm sn nn cm cn).mp le)
    ((Range.cube_order p anc ab sn sm nm cn cm).mp le)
  exact p.cancel_right nm (ab mad) (ab nbd)

theorem read_self (r : ReturnsAt K e f o) (k : K x y d) (l : K u v d)
    (a₁ : Projective.pairing (Links K) e x y a) (a₂ : Projective.pairing (Links K) e y x a)
    (b₁ : Projective.pairing (Links K) e u v b) (b₂ : Projective.pairing (Links K) e v u b) :
    a=b := by
  obtain ⟨p,anc,ab,ag⟩ := geometry r
  obtain ⟨_,⟨_,xy,sum⟩,cu⟩ := (ag _ _ _).mp k
  obtain ⟨_,⟨_,uv,other⟩,cv⟩ := (ag _ _ _).mp l
  obtain rfl := pair_unique p xy a₁
  obtain rfl := pair_unique p uv b₁
  have sa := (p.incidence.projective_plus p.moves _ _ _).mp sum
  have sb := (p.incidence.projective_plus p.moves _ _ _).mp other
  have fa := (adjoint_unit p).add p (pair_hermitian p xy a₂) sa sa
  have fb := (adjoint_unit p).add p (pair_hermitian p uv b₂) sb sb
  obtain rfl := fixed_cubic p anc ab fa fb cu cv
  exact (Seed.moves p.incidence p.moves).cancel p.origin sa sb

#print axioms fixed_cubic
#print axioms read_self
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
