import ReturnOrbitObserve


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

/-- Every scalar square has a square in its forward position exactly
    when there is one in its backward position. -/
theorem ro_detect (p : Spine Q e f o) (ab : Abelian Q e f) :
    ro_blind Q (fun x => ∃ t, Times Q e f t t x) := by
  apply ro_blind_iff.mpr
  rintro M N m x y z xy yz ⟨w,ww⟩
  obtain ⟨a,ea⟩ := m.1.1 e
  have ax := sc_product p m ea (product_axis ww) xy
  have ay := sc_product p m ea (product_axis ax) yz
  have ra := (product_axes ax).1
  obtain ⟨u,au⟩ := p.product ra ra
  obtain ⟨v,av⟩ := p.product ra (product_axes ww).1
  exact ⟨v,product_rectangle p ab av av au ww (p.associate au ax ay)⟩

/-- The single observation at the unit already detects the whole
    square-root obstruction. Only incidence motions are tested. -/
theorem ro_test (r : ReturnsAt K e f o)
    (obs : ∀ S, ro_blind (Links K) S → S e → ∀ M N, sc_pair (Links K) M N →
      ∀ a, M e a → S a) : cl_full K := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  apply (cl_iff r).mpr
  apply (script_sign_history_iff r).mpr
  apply (script_sign_squares_iff r).mpr
  intro x rx
  rcases rl_once_of r x rx with eq|⟨M,N,m,s⟩
  · subst x
    exact ⟨o,p.times_zero_left (zero_axis p.origin)⟩
  obtain ⟨y,ey⟩ := m.1.1 e
  have yx := (s y).mp ⟨y,ey,fun _ => Iff.rfl⟩
  exact obs _ (ro_detect p ab) ⟨e,p.unit_left (.inl rfl)⟩ _ _ (sc_basic m) x (yx ▸ ey)

theorem ro_full (r : ReturnsAt K e f o) (law : ro_law (Links K)) : cl_full K :=
  ro_test r fun _ s se _ _ m _ ea => law _ s _ _ m _ _ ea se

#print axioms ro_detect
#print axioms ro_test
#print axioms ro_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
