import ReturnGeoCross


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

variable {U V : X → X → Prop} {S : X → Prop}

/-- One surviving comparison for each motion forces the two orders
    of composition to agree on every point, up to repeated names. -/
theorem ge_commute (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e)
    (neq : e≠o) (loc : ge_axis Q e o) (m : sc_pair Q M N)
    (cross : ge_cross Q e M N) (p : sc_pair Q U V)
    (xy : Chain U M x y) (xz : Chain M U x z) : SameRow Q y z := by
  obtain ⟨i,j,b,l,k,ei,ej,jb,il,lk,bk⟩ := cross U V p
  have left := sc_join p m
  have right := sc_join m p
  obtain ⟨a,ea⟩ := right.1.1 e
  have eb : Chain U M e b := ⟨j,ej,jb⟩
  have ak := (right.2.2 ea (show Chain N V i k from ⟨l,il,lk⟩)).mp ei
  exact ge_faithful sym live neq loc left right eb ea
    (ge_touch (ge_same_direction left right eb ea) bk ak) xy xz

theorem ge_saturate (p : sc_pair Q U V) :
    ∃ P, sc_pair Q P V ∧ ∀ x y z, U x y → SameRow Q y z → P x z := by
  let P := fun x z => ∃ y, U x y ∧ SameRow Q y z
  have inc {x y} (xy : U x y) : P x y := ⟨y,xy,fun _ => Iff.rfl⟩
  refine ⟨P,⟨⟨fun x => (p.1.1 x).imp (fun _ => inc),
    fun y => (p.1.2.1 y).imp (fun _ => inc),?_⟩,p.2.1,?_⟩,fun _ y _ xy r => ⟨y,xy,r⟩⟩
  · rintro x z ⟨y,xy,r⟩ k
    apply (p.1.2.2 xy k).trans
    constructor
    · rintro ⟨b,rb,t⟩
      exact ⟨b,rb,fun a => (t a).trans (r a)⟩
    rintro ⟨b,rb,t⟩
    exact ⟨b,rb,fun a => (t a).trans (r a).symm⟩
  rintro _ _ _ _ ⟨_,xy,row⟩ uv
  exact (p.2.2 xy uv).trans (row _)

#print axioms ge_commute
#print axioms ge_saturate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
