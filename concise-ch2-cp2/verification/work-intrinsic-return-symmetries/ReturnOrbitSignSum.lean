import ReturnNextEntry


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

variable {L : X → X → X → Prop}
variable {x' y' z' w' u' v' : X}

/-- If a sum is preserved then preservation of one term is
    equivalent to preservation of the other term. -/
theorem ro_sign_cancel (p : Spine Q e f o)
    (l : Plus Q e f a b c) (r : Plus Q e f d h c) : a=d ↔ b=h := by
  have op := Seed.moves p.incidence p.moves
  constructor
  · rintro rfl
    exact op.cancel p.origin l r
  rintro rfl
  exact op.cancel p.origin (op.commute p.origin l) (op.commute p.origin r)

/-- Both possible readings are additive on a common row. -/
theorem ro_sign_add (p : Spine Q e f o)
    (sum : IntrinsicSum Q x y z) (other : IntrinsicSum Q x' y' z') :
    (SameProbes Q z w z' w' → (SameProbes Q x w x' w' ↔ SameProbes Q y w y' w')) ∧
    (SameProbes Q z w w' z' → (SameProbes Q x w w' x' ↔ SameProbes Q y w w' y')) := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,rx,l,_⟩ := pair_value p x w
  obtain ⟨_,ry,r,_⟩ := pair_value p y w
  obtain ⟨_,g⟩ := op.sum_exists p.origin rx ry
  have t := add_first p sum l r g
  constructor
  · obtain ⟨_,ru,a,_⟩ := pair_value p x' w'
    obtain ⟨_,rv,b,_⟩ := pair_value p y' w'
    obtain ⟨_,s⟩ := op.sum_exists p.origin ru rv
    intro h
    obtain rfl := (probe_equal p t (add_first p other a b s)).mp h
    exact (probe_equal p l a).trans ((ro_sign_cancel p g s).trans (probe_equal p r b).symm)
  obtain ⟨_,ru,a,_⟩ := pair_value p w' x'
  obtain ⟨_,rv,b,_⟩ := pair_value p w' y'
  obtain ⟨_,s⟩ := op.sum_exists p.origin ru rv
  intro h
  obtain rfl := (probe_equal p t (add_second p other a b s)).mp h
  exact (probe_equal p l a).trans ((ro_sign_cancel p g s).trans (probe_equal p r b).symm)

theorem ro_sign_flip (p : Spine Q e f o) (h : SameProbes Q x y u v) :
    SameProbes Q y x v u := by
  obtain ⟨_,_,xy,_⟩ := pair_value p x y
  obtain ⟨_,_,yx,_⟩ := pair_value p y x
  obtain ⟨_,_,uv,_⟩ := pair_value p u v
  obtain ⟨_,_,vu,_⟩ := pair_value p v u
  obtain rfl := (probe_equal p xy uv).mp h
  exact (probe_equal p yx vu).mpr
    (adjoint_unique p (pair_hermitian p xy yx) (pair_hermitian p uv vu))

/-- A sign at a sum forces consistency at two inputs. There is
    no decision procedure for arbitrary propositions in this step. -/
theorem ro_sign_join {P R S T : Prop} (x : P ∨ R) (y : S ∨ T)
    (sum : (P ↔ S) ∨ (R ↔ T)) : (P ∧ S) ∨ (R ∧ T) := by
  rcases x with a|b <;> rcases y with c|d
  · exact .inl ⟨a,c⟩
  · exact sum.imp (fun eq => ⟨a,eq.mp a⟩) (fun eq => ⟨eq.mpr d,d⟩)
  · exact sum.imp (fun eq => ⟨eq.mpr c,c⟩) (fun eq => ⟨b,eq.mp b⟩)
  exact .inr ⟨b,d⟩

#print axioms ro_sign_cancel
#print axioms ro_sign_add
#print axioms ro_sign_flip
#print axioms ro_sign_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

