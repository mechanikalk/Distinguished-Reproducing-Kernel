import ReturnOrbitSignTrace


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

/-- The image of a sum can be compared to the sum of the images using
    only the three test points already in the source. -/
theorem ro_sign_residual (p : Spine Q e f o)
    (cell : ∀ {x y u v}, D x u → D y v → SameProbes Q x y u v ∨ SameProbes Q x y v u)
    (dx : D x x') (dy : D y y') (dz : D z z') (dw : D w w')
    (sum : IntrinsicSum Q x y z) (other : IntrinsicSum Q x' y' u)
    (gap : IntrinsicSum Q u d z') : ro_sign_trace Q e f d w' o := by
  obtain ⟨_,l⟩ := ro_sign_tr_full p x w
  obtain ⟨_,r⟩ := ro_sign_tr_full p y w
  obtain ⟨_,s⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (ro_sign_tr_axis l) (ro_sign_tr_axis r)
  exact ro_sign_tr_cancel p gap
    (ro_sign_tr_add p other (ro_sign_tr_keep p l (cell dx dw)) (ro_sign_tr_keep p r (cell dy dw)) s)
    (ro_sign_tr_keep p (ro_sign_tr_add p sum l r s) (cell dz dw))

/-- No surjectivity is needed. The residual is orthogonal in the
    symmetrized pairing to all three images, hence to itself. -/
theorem ro_sign_push (p : Spine Q e f o)
    (cell : ∀ {x y u v}, D x u → D y v → SameProbes Q x y u v ∨ SameProbes Q x y v u)
    (dx : D x x') (dy : D y y') (dz : D z z') (sum : IntrinsicSum Q x y z) :
    IntrinsicSum Q x' y' z' := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨u,other⟩ := sum_full p x' y'
  obtain ⟨d,gap⟩ := nr_probe_chord p z' u
  have ort {w w' : X} (dw : D w w') := ro_sign_tr_flip p
    (ro_sign_residual p cell dx dy dz dw sum other gap)
  have ud := ro_sign_tr_add p other (ort dx) (ort dy) (op.plus_zero (zero_axis p.origin) p.origin)
  have dzero := ro_sign_tr_zero p (ro_sign_tr_cancel p gap ud (ort dz))
  subst d
  obtain ⟨_,_,uo,_⟩ := pair_value p u o
  have same := nr_probe_separate p gap
    (add_first p gap uo (origin_pair p o) (op.plus_zero uo.1 p.origin)) uo
  obtain ⟨_,_,_,_,_,_,gx,gy,l,r,gu⟩ := (p.incidence.intrinsic_sum p.moves _ _ _).mpr other
  obtain ⟨_,_,gz⟩ := p.cover z'
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gz gu same
  exact (p.incidence.intrinsic_sum p.moves _ _ _).mp ⟨_,_,_,_,_,_,gx,gy,l,r,gz⟩

#print axioms ro_sign_residual
#print axioms ro_sign_push
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

