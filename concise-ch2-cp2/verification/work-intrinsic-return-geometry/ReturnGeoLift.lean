import ReturnGeoCommute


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

/-- A single walk carries a second point along in any paired frame.
    The two final names may differ but the rows must agree. -/
theorem ge_joint (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e)
    (neq : e≠o) (loc : ge_axis Q e o) (m : sc_pair Q M N)
    (cross : ge_cross Q e M N) (p : sc_pair Q U V)
    (eb : U e b) (w : ge_walk Q e M S a) :
    ∃ z v, rb_walk Q e b M S a z ∧ U a v ∧ SameRow Q v z := by
  apply w (fun A x => ∃ z v, rb_walk Q e b M A x z ∧ U x v ∧ SameRow Q v z)
  · intro x ex
    obtain ⟨z,bz⟩ := m.1.1 b
    obtain ⟨v,xv⟩ := p.1.1 x
    have same := ge_commute sym live neq loc m cross p
      (x:=e) (y:=z) (z:=v) ⟨b,eb,bz⟩ ⟨x,ex,xv⟩
    exact ⟨z,v,fun _ start _ => start _ _ ex bz,xv,fun t => (same t).symm⟩
  rintro A x y ⟨z,v,run,xv,row⟩ xy
  obtain ⟨t,zt⟩ := m.1.1 z
  obtain ⟨d,vd⟩ := m.1.1 v
  obtain ⟨k,yk⟩ := p.1.1 y
  have tk := ge_commute sym live neq loc m cross p
    (x:=x) (y:=d) (z:=k) ⟨v,xv,vd⟩ ⟨y,xy,yk⟩
  have dt := (ge_rows m vd zt).mp row
  exact ⟨t,k,fun P start step => step _ _ _ _ _ (run P start step) xy zt,yk,
    fun j => (tk j).symm.trans (dt j)⟩

theorem ge_local (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e)
    (neq : e≠o) (loc : ge_axis Q e o) : rb_local Q e o := by
  intro a b ra rb
  rcases loc a ra with eq|⟨M,N,S,m,cross,w,sa,ret⟩
  · exact .inl eq
  rcases ge_target live loc rb with eq|⟨⟨U,V,p,eb⟩,_⟩
  · exact .inr (.inl eq)
  obtain ⟨z,v,run,av,row⟩ := ge_joint sym live neq loc m cross p eb w
  obtain ⟨P,ps,close⟩ := ge_saturate p
  exact .inr (.inr ⟨M,N,P,V,S,z,m,ps,close _ _ _ eb (fun _ => Iff.rfl),
    close _ _ _ av row,run,sa,ret⟩)

#print axioms ge_joint
#print axioms ge_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
