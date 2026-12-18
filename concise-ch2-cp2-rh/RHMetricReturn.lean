import RHRadialGram

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q R M D P : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f i : X}

/-- Changing the presentation of the same two tables preserves the
    radial reading in both directions, including its domain of definition.
    Each direction carries the same seven witnesses. -/
theorem radial_return (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (sol : rax_solution R i K L) :
    i = e ∧ Origin R o ∧
    (∀ sign x y d, RadialGram Q e o sign x y d ↔ RadialGram R i o sign x y d) ∧
    (∀ x y z, IntrinsicSum Q x y z ↔ IntrinsicSum R x y z) ∧
    (∀ x y z, am_mul Q e o x y z ↔ am_mul R i o x y z) := by
  obtain ⟨ie,origin,_,read,_⟩ := hs_exact_metric_return w pin k' l' sol
  obtain ⟨j,_,_,_,_,g,p,r⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨_,oj,add,_,mul,_⟩ := hs_comparison_unique w k' l' g p r
  have jo := pin (rw_exact pin (am_null w)) (am_rev oj)
  subst i
  subst j
  refine ⟨rfl,origin,?_,add,mul⟩
  intro sign x y d
  constructor
  · rintro ⟨q,t,a,u,b,v,k,xy,xo,yo,uv,dk⟩
    exact ⟨q,t,a,u,b,v,k,(read sign e x e y q t).mp xy,
      (read sign e x e o a u).mp xo,(read sign e y e o b v).mp yo,
      (mul u v k).mp uv,(mul d k q).mp dk⟩
  rintro ⟨q,t,a,u,b,v,k,xy,xo,yo,uv,dk⟩
  exact ⟨q,t,a,u,b,v,k,(read sign e x e y q t).mpr xy,
    (read sign e x e o a u).mpr xo,(read sign e y e o b v).mpr yo,
    (mul u v k).mpr uv,(mul d k q).mpr dk⟩

#print axioms radial_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
