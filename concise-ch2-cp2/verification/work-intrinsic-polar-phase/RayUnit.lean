import RayCriteria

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


/-- Cube roots of the unit need not be unique on the scalar plane.
    A self-adjoint cube root of the unit is forced to be the unit. -/
theorem self_cube_one (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (fix : Adjoint Q e f a a) (cu : Cube Q e a e) : a=e := by
  have ee := p.unit_left (x:=e) (.inl rfl)
  have mul := p.incidence.projective_times p.moves
  have one : Cube Q e e e := ⟨e,(mul _ _ _).mpr ee,(mul _ _ _).mpr ee⟩
  obtain ⟨b,sq,be⟩ := cu
  have aa := (mul _ _ _).mp sq
  have sb : SquareValue Q e f b := ⟨a,a,fix,aa⟩
  have cb := Range.cube_pair p ab (show Cube Q e a e from ⟨b,sq,be⟩)
    (show Cube Q e a e from ⟨b,sq,be⟩) aa ee
  have le := norm_refl p (x:=e) (.inl rfl)
  have eq := norm_antisymm p ((Range.cube_order p anc ab sb (unit_square p) p.unit cb one).mp le)
    ((Range.cube_order p anc ab (unit_square p) sb (live_factors p be p.unit).1 one cb).mp le)
  subst b
  exact p.incidence.rays.single (p.unit_left fix.radial) ((mul _ _ _).mp be)

/-- A comparison equal to the constant row detects orthogonality
    when the uncubed pairing agrees in the two orders. -/
theorem unit_iff_perp (r : ReturnsAt K e f o)
    (sym : ∀ a, Projective.pairing (Links K) e x y a → Projective.pairing (Links K) e y x a) :
    K x y e ↔ Projective.pairing (Links K) e x y o := by
  obtain ⟨p,anc,ab,ag⟩ := geometry r
  constructor
  · intro ke
    obtain ⟨c,⟨t,xy,plus⟩,cube⟩ := (ag _ _ _).mp ke
    have fixed := pair_hermitian p xy (sym _ xy)
    have sum := (p.incidence.projective_plus p.moves _ _ _).mp plus
    obtain rfl := self_cube_one p anc ab ((adjoint_unit p).add p fixed sum sum) cube
    obtain rfl := (Seed.moves p.incidence p.moves).cancel p.origin sum
      ((Seed.moves p.incidence p.moves).plus_zero (.inl rfl) p.origin)
    exact xy
  exact fun perp => Range.copy_entry r (r.1.1 y) (pair_zero_left p y) perp

#print axioms self_cube_one
#print axioms unit_iff_perp
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
