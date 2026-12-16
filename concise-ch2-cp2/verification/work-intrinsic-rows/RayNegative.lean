import RayRadius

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


/-- A negative comparison at the unit rules out a pole. On a
    symmetric pairing it reads exactly the same orthogonality. -/
theorem negative_iff_perp (r : ReturnsAt K e f o)
    (sym : ∀ a, Projective.pairing (Links K) e x y a → Projective.pairing (Links K) e y x a) :
    Dual (Links K) e false x y e ↔ Projective.pairing (Links K) e x y o := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  have mul := p.incidence.projective_times p.moves
  have tee := (mul e e e).mpr (p.unit_left (.inl rfl))
  have plus := p.incidence.projective_plus p.moves
  constructor
  · rintro ⟨c,⟨t,xy,sub⟩,d,cube,alt⟩
    have inv : Projective.times (Links K) e d e e :=
      alt.elim (fun z => (p.unit z.2).elim) (fun h => h)
    have de := (mul _ _ _).mp inv
    have eq := p.incidence.rays.single (p.unit_right (product_axes de).1) de
    subst d
    have eqn := (plus t c e).mp sub
    have fix := pair_hermitian p xy (sym _ xy)
    have rc := (show Projective.plus (Links K) e t c e from sub).2.1
    obtain ⟨b,cb⟩ := adjoint_exists p rc
    obtain ⟨g,sum⟩ := op.sum_exists p.origin xy.1 cb.1
    have fst := adjoint_unique p (fix.add p cb eqn sum) (adjoint_unit p)
    subst g
    have bc := op.cancel p.origin sum eqn
    subst b
    have ce := self_cube_one p anc ab cb cube
    subst c
    have zero := op.cancel p.origin (op.commute p.origin eqn) (op.plus_zero (.inl rfl) p.origin)
    exact zero ▸ xy
  intro xy
  exact ⟨e,⟨o,xy,(plus _ _ _).mpr (op.commute p.origin (op.plus_zero (.inl rfl) p.origin))⟩,
    e,⟨e,tee,tee⟩,Or.inr tee⟩

theorem scale_back (p : Spine Q e f o) (ny : ¬ Origin Q y) (sc : ProjectiveScale Q e a x y) :
    ∃ b, ProjectiveScale Q e b y x := by
  obtain ⟨_,_,u,m,_,g,row⟩ := sc
  obtain ⟨_,rad,rr⟩ := total_aligned_flip (show Aligned Q x y from ⟨u,m.ray g,row⟩)
  obtain ⟨b,h,_,w,m,me,t,rw⟩ := radial_scale p ny rad
  exact ⟨b,h,_,w,m,me,t,fun q => (rw q).trans (rr q)⟩

#print axioms negative_iff_perp
#print axioms scale_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
