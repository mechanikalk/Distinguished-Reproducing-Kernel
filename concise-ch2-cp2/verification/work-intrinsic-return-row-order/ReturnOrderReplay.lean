import ReturnOrderExponent
import ReturnOrderMark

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
theorem rret_count (d : Equivalent Q N) (h : rc_count Q e o a) : rc_count N e o a :=
  h (rc_count N e o) (fun _ z => rc_null ((d.row _ _).mp z))
    (fun _ _ ha s => rc_succ ha ((d.sum _ _ _).mp s))

theorem rret_power (d : Equivalent Q N) (p : rpow_at Q e o x a y) : rpow_at N e o x a y :=
  p.2 (rpow_at N e o x)
    (fun _ _ bo ye => rpow_null ((aligned_change d _ _).mp p.1)
      ((d.row _ _).mp bo) ((d.row _ _).mp ye))
    (fun _ _ _ _ k s m => rpow_succ k ((d.sum _ _ _).mp s) (au_mul d m))

theorem rret_eval (d : Equivalent Q N) (p : rgc_eval Q e o a x y z) : rgc_eval N e o a x y z := by
  obtain ⟨b,u,v,s,t⟩ := p
  exact ⟨b,u,au_value d v,(d.sum _ _ _).mp s,rret_power d t⟩

theorem rret_partner (d : Equivalent Q N) (p : rgc_partner Q e o a x y z) :
    rgc_partner N e o a x y z := by
  obtain ⟨v,b,u,k,g,n,s,t,l⟩ := p
  exact ⟨v,b,u,k,au_value d g,(d.sum _ _ _).mp n,(d.sum _ _ _).mp s,rret_power d t,
    l.imp (fun h => ⟨(d.row _ _).mp h.1,(d.row _ _).mp h.2⟩) (au_mul d)⟩

/-- Reconstruction at a fixed exponent uses the same marks. Which face
    gives the input is determined by the diagonal test, independently of
    the exponent. -/
theorem rret_face (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) :
    (Q e e → Equivalent Q (Links (rgc_partner Q e o a))) ∧
    (¬ Q e e → Equivalent Q (Links (rgc_eval Q e o a))) := by
  obtain ⟨u,v⟩ := rgc_links w ha na
  exact ⟨fun on' x y => (((ac_links w).1 on').1 x y).trans (v x y).symm,
    fun off x y => (((ac_links w).2 off).1 x y).trans (u x y).symm⟩

theorem rret_replay (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) :
    ∃ N, ((Q e e ∧ N = Links (rgc_partner Q e o a)) ∨
        (¬ Q e e ∧ N = Links (rgc_eval Q e o a))) ∧
      Equivalent Q N ∧ rw_marked N e o f M D P ∧ rc_count N e o a ∧ ¬ SameRow N a o ∧
      ∀ x y z, (rgc_eval Q e o a x y z ↔ rgc_eval N e o a x y z) ∧
        (rgc_partner Q e o a x y z ↔ rgc_partner N e o a x y z) := by
  suffices ∃ N, ((Q e e ∧ N = Links (rgc_partner Q e o a)) ∨
      (¬ Q e e ∧ N = Links (rgc_eval Q e o a))) ∧ Equivalent Q N by
    obtain ⟨N,c,d⟩ := this
    exact ⟨N,c,d,au_marked d w,rret_count d ha,fun h => na ((d.row _ _).mpr h),
      fun _ _ _ => ⟨⟨rret_eval d,rret_eval d.reverse⟩,
        ⟨rret_partner d,rret_partner d.reverse⟩⟩⟩
  rcases rt_decide w with h|h
  · exact ⟨_,.inl ⟨h,rfl⟩,(rret_face w ha na).1 h⟩
  exact ⟨_,.inr ⟨h,rfl⟩,(rret_face w ha na).2 h⟩

#print axioms rret_count
#print axioms rret_power
#print axioms rret_eval
#print axioms rret_partner
#print axioms rret_face
#print axioms rret_replay
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
