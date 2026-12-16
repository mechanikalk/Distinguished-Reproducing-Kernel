import LocalProbe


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

/-- Each aligned point except the marked exception is the exact
    endpoint of repeating a linked motion. Only its intermediate
    point is named. The two relations can vary over all candidates. -/
def lg_repeat (K : X → X → X → Prop) (e o : X) :=
  ∀ x, Aligned (Links K) e x → x=o ∨ ∃ z, ∀ y,
    (∃ M N, LinkedPair K M N ∧ M e z ∧ M z y) ↔ y=x

theorem lg_cover (rep : lg_repeat K e o) : AxisCover K e o := by
  intro x ax
  rcases rep x ax with eq|⟨z,h⟩
  · exact .inl eq
  obtain ⟨_,_,m,ez,zx⟩ := (h x).mpr rfl
  exact .inr (pair_then ⟨_,_,m,ez⟩ ⟨_,_,m,zx⟩)

/-- The return allows every output row to be substituted in a
    linked motion. Exactness of the repeated observation pins the name. -/
theorem lg_replace (g : OrbitEquation K e f o)
    (m : LinkedPair K M N) (ez : M e z) (zx : M z x)
    (row : SameRow (Links K) x y) :
    ∃ U V, LinkedPair K U V ∧ U e z ∧ U z y := by
  have line : LineMotion (Links K) (SameRow (Links K)) := by
    refine ⟨fun _ => ⟨_,fun _ => Iff.rfl⟩,fun _ => ⟨_,fun _ => Iff.rfl⟩,?_⟩
    intro u v h k
    exact ⟨fun ⟨_,r,a⟩ => ⟨_,r,fun t => (a t).trans (h t)⟩,
      fun ⟨_,r,a⟩ => ⟨_,r,fun t => (a t).trans (h t).symm⟩⟩
  have rows : LinkedPair K (SameRow (Links K)) (SameRow (Links K)) :=
    ⟨line,line,fun a b k => ⟨g.rows.2.2 a b k,g.rows.2.2 b a k⟩⟩
  exact ⟨_,_,linked_join m rows,⟨_,ez,fun _ => Iff.rfl⟩,_,zx,row⟩

theorem lg_axis (g : OrbitEquation K e f o) (rep : lg_repeat K e o)
    (ho : Origin (Links K) o) (ne : ¬ Origin (Links K) e) : AxisOrbit K e o := by
  refine ⟨lg_cover rep,?_⟩
  intro a b pa pb
  obtain ⟨z,h⟩ := (rep b pb.aligned).resolve_left
    (fun eq => pb.live ne (eq.symm ▸ ho))
  obtain ⟨_,_,m,ez,zb⟩ := (h b).mpr rfl
  obtain ⟨c,rad,row⟩ := (pair_then (pair_back pa) pb).aligned
  have cb := (h c).mp (lg_replace g m ez zb (fun t => (row t).symm))
  exact cb ▸ rad

theorem lg_single (r : ReturnsAt K e f o)
    {U V : X → X → Prop} (m : LinkedPair K M N) (n : LinkedPair K U V)
    (ez : M e z) (ez' : U e z) (zx : M z x) (zy : U z y) : y=x := by
  have row := (script_sign_determine r m n r.active ez ez' (fun _ => Iff.rfl)).1 z x y zx zy
  have px : Partner K e x := pair_then ⟨_,_,m,ez⟩ ⟨_,_,m,zx⟩
  exact r.1.2.2.1.regular r.active r.spine.origin px.aligned row

theorem lg_history (r : ReturnsAt K e f o) :
    lg_repeat K e o ↔ script_sign_history K := by
  have eq := (script_sign_history_iff r).trans (script_sign_one_iff r r.active)
  constructor
  · intro h
    apply eq.mpr
    intro x px
    obtain ⟨z,test⟩ := (h x px.aligned).resolve_left
      (fun t => px.live r.active (t.symm ▸ r.spine.origin))
    obtain ⟨M,N,m,ez,zx⟩ := (test x).mpr rfl
    exact ⟨_,_,_,m,ez,zx⟩
  intro h x ax
  rcases r.1.2.2.1.1 x ax with t|p
  · exact .inl t
  obtain ⟨M,N,z,m,ez,zx⟩ := eq.mp h x p
  refine .inr ⟨z,fun y => ⟨?_,fun yx => ⟨M,N,m,ez,yx.symm ▸ zx⟩⟩⟩
  rintro ⟨_,_,n,ea,ay⟩
  exact lg_single r m n ez ea zx ay

#print axioms lg_repeat
#print axioms lg_cover
#print axioms lg_replace
#print axioms lg_axis
#print axioms lg_single
#print axioms lg_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
