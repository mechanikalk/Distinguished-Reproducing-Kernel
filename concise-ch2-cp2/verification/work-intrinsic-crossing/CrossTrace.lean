import CrossUniform
import CrossAdd

/-! The graph of a finite expression uses row incidence and the marks.
Every individual expression has one output. The last theorem isolates
the additional content of a simultaneous assignment of all outputs. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

def CrossStep (Q : X → X → Prop) (e f x y z : X) :=
  Radial Q e y ∧ ∃ t, CrossAt Q y y t ∧ CrossAdd Q e f x t z

theorem cross_step_iff (h : Three Q e f i) (sw : Sweep Q e) :
    CrossStep Q e f x y z ↔ Seed.Shift Q e x y z := by
  constructor
  · rintro ⟨ry,t,c,a⟩
    exact ⟨t,c.mate h ry,(projective_plus h _ _ _).mpr (a.sound h)⟩
  rintro ⟨t,m,s⟩
  obtain ⟨u,c⟩ := cross_exists h sw y y
  obtain rfl := m.unique h (c.mate h m.1)
  exact ⟨m.1,_,c,(cross_add_iff h sw).mpr ((projective_plus h _ _ _).mp s)⟩

def CrossValue (Q : X → X → Prop) (e f i : X) (t : Seed.Expr) (x : X) : Prop :=
  Seed.Expr.rec (motive:=fun _ => X → Prop) (Origin Q) (fun v => v=e) (fun v => v=i)
    (fun _ _ A B z => ∃ a b, A a ∧ B b ∧ CrossStep Q e f a b z) t x

theorem cross_value_iff (h : Three Q e f i) (sw : Sweep Q e) (a : Seed.Expr) :
    CrossValue Q e f i a x ↔ a.Value Q e i x := by
  induction a generalizing x with
  | zero | unit | imag => exact Iff.rfl
  | shift a b ha hb =>
    exact exists_congr fun u => exists_congr fun v =>
      and_congr (ha (x:=u)) (and_congr (hb (x:=v)) (cross_step_iff h sw))

theorem cross_value_unique (h : Three Q e f i) (sw : Sweep Q e) (a : Seed.Expr) :
    ∃ x, Radial Q e x ∧ CrossValue Q e f i a x ∧ ∀ y, CrossValue Q e f i a y → y=x := by
  obtain ⟨x,r,v,u⟩ := a.value h
  exact ⟨x,r,(cross_value_iff h sw a).mpr v,fun y g => u y ((cross_value_iff h sw a).mp g)⟩

theorem cross_interpreter_iff (h : Three Q e f i) (sw : Sweep Q e) :
    (∃ V : Seed.Expr → X, ∀ a, CrossValue Q e f i a (V a)) ↔ Uniform Q e f i :=
  Iff.trans (exists_congr fun _ => forall_congr' fun a => cross_value_iff h sw a)
    ((uniform_iff_interpreter h).trans (interpreter_iff h)).symm

#print axioms CrossStep
#print axioms cross_step_iff
#print axioms CrossValue
#print axioms cross_value_iff
#print axioms cross_value_unique
#print axioms cross_interpreter_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
