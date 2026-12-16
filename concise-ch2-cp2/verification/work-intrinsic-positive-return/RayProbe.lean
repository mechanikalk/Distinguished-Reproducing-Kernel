import RayAxes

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


/-- Axis probes against one compact zero set and one negative pole set.
    Disjointness is tested with ordinary compact zeros in the whole table.
    The statement requires no operator, scalar multiplication or averaging. -/
theorem probe_roots (r : ReturnsAt K e f o) :
    (let Q := Links K
     let M := Dual Q e false
     ∃ x y, x ≠ o ∧
       (∀ a b, Grid Q e f o a b → (K y a o ↔ M x b o) ∧ (K y b o ↔ K x a o)) ∧
       ¬ ∃ z, K x z o ∧ K y z o) ↔ CentreRoots K := by
  refine Iff.trans ?_ ((ray_test r).trans (Cycle.roots r))
  constructor
  · rintro ⟨x,y,nx,probe,no⟩
    refine ⟨x,y,fun ox => nx (r.spine.pin ox),(skew_axes r).mpr probe,?_⟩
    rintro ⟨z,xz,yz⟩
    exact no ⟨z,(compact_link r).mpr xz,(compact_link r).mpr yz⟩
  rintro ⟨x,y,nx,t,no⟩
  refine ⟨x,y,fun eq => nx (eq.symm ▸ r.spine.origin),(skew_axes r).mp t,?_⟩
  rintro ⟨z,xz,yz⟩
  exact no ⟨z,(compact_link r).mp xz,(compact_link r).mp yz⟩

/-- Equivalent positive observations using the same two lists of axis
    probes. One comparison to the compact swap survives both signed swaps.
    The shared entry and all four points occur in the first radial hull. -/
theorem probe_return (r : ReturnsAt K e f o) :
    (let Q := Links K
     let M := Dual Q e false
     let U := Range.Hull K (Growth.Stage K 1)
     ∃ x z y u d, x ≠ o ∧ U x ∧ U z ∧ U y ∧ U u ∧ U d ∧
       (∀ a b, Grid Q e f o a b →
         (K z a o ↔ K x b o) ∧ (K z b o ↔ K x a o) ∧
         (K y a o ↔ M x b o) ∧ (K y b o ↔ K x a o) ∧
         (K u a o ↔ M y b o) ∧ (K u b o ↔ K y a o)) ∧
       K x z d ∧ K y z d ∧ K u z d) ↔ CentreRoots K := by
  refine Iff.trans ?_ (inside_iff r)
  constructor
  · rintro ⟨x,z,y,u,d,nx,hx,hz,hy,hu,hd,read,k,l,m⟩
    refine ⟨x,z,y,u,d,hx,hz,hy,hu,hd,fun ox => nx (r.spine.pin ox),
      (self_axes r).mpr ?_,(skew_axes r).mpr ?_,(skew_axes r).mpr ?_,k,l,m⟩
    · exact fun a b g => ⟨(read a b g).1,(read a b g).2.1⟩
    · exact fun a b g => ⟨(read a b g).2.2.1,(read a b g).2.2.2.1⟩
    exact fun a b g => (read a b g).2.2.2.2
  rintro ⟨x,z,y,u,d,hx,hz,hy,hu,hd,nx,s,t,t',k,l,m⟩
  refine ⟨x,z,y,u,d,fun eq => nx (eq.symm ▸ r.spine.origin),hx,hz,hy,hu,hd,?_,k,l,m⟩
  intro a b g
  obtain ⟨h₁,h₂⟩ := (self_axes r).mp s a b g
  obtain ⟨t₁,t₂⟩ := (skew_axes r).mp t a b g
  exact ⟨h₁,h₂,t₁,t₂,(skew_axes r).mp t' a b g⟩

#print axioms probe_roots
#print axioms probe_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
