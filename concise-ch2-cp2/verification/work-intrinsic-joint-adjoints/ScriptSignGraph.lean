import ScriptSignStream

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y z : X} {A D F : Nat → Nat}

open Concise.NativeIncidenceDiagram (GaussianCode PointEncoded NormGraph)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Conjugate)
open Positive Flow


open Flow.Moving

theorem script_sign_pred {n : Nat} (pos : 0 < n) : n.pred.succ = n := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ pos).elim
  | succ => rfl

theorem script_sign_modulus (h : Basis.Basic Q e f i)
    (pos : ∀ n, 0 < D n) (l : Arrive Q e f i (fun n => Root.realCode (A n) (D n)) z) :
    Modulus A D (fun k => k*k) := by
  intro k r s a b
  have ax := (ScriptLimit.axial_speed h (l.1 (k*k) r s a b) k (Nat.le_succ _)).1
  change Close (A r) (D r).pred.succ (A s) (D s).pred.succ k at ax
  rw [script_sign_pred (pos r),script_sign_pred (pos s)] at ax
  exact ax

theorem script_sign_replace {C E : Nat → GaussianCode} (l : Arrive Q e f i C x)
    (same : ∀ n, C n = E n) : Arrive Q e f i E x := by
  constructor
  · intro n r s a b
    rw [← same r,← same s]
    exact l.1 n r s a b
  intro c p
  obtain ⟨k,t⟩ := l.2 c p
  refine ⟨k,fun n hn u enc => ?_⟩
  rw [← same n] at enc
  exact t n hn u enc

/-- Nonnegative rational samples have a fixed root with its own
    nonnegative rational samples. They can be used again, even
    when no positive lower bound on the limit is available. -/
theorem script_sign_graph (h : Basis.Basic Q e f i) (g : Flow.Continuity Q e f i)
    (pos : ∀ n, 0 < D n)
    (l : Arrive Q e f i (fun n => Root.realCode (A n) (D n)) z) :
    ∃ x, Conjugate Q e f x x ∧ Times Q e f x x z ∧
      ∃ B E : Nat → Nat, (∀ n, 0 < E n) ∧ Arrive Q e f i (fun n => Root.realCode (B n) (E n)) x := by
  let F := fun n : Nat => n*n
  have speed := script_sign_modulus h pos l
  let C := script_sign_sample A pos F
  let T := fun k => Root.realCode (A (script_sign_index F k)) (D (script_sign_index F k))
  have rap := script_sign_stream A pos h speed
  obtain ⟨x,lim⟩ := g.finish rap
  have both : Arrive Q e f i C x := ⟨rap,lim⟩
  have lo := both.later (fun n => n+n) (fun _ => Nat.le_add_right _ _)
  have hi := both.later (fun n => (n+n).succ) (fun _ => Nat.le.step (Nat.le_add_right _ _))
  have target : Arrive Q e f i T z := l.later (script_sign_index F) (Moving.late (fun n => F (n*n)))
  have each (k : Nat) :
      ∃ a b c, PointEncoded Q e f i (C (k+k)) a ∧ PointEncoded Q e f i (C (k+k).succ) b ∧
        PointEncoded Q e f i (T k) c ∧ Conjugate Q e f a a ∧ Times Q e f a b c := by
    obtain ⟨a,ha⟩ := ScriptLimit.encode h (C (k+k))
    obtain ⟨b,hb⟩ := ScriptLimit.encode h (C (k+k).succ)
    obtain ⟨c,hc⟩ := ScriptLimit.encode h (T k)
    refine ⟨a,b,c,ha,hb,hc,?_⟩
    unfold C at ha hb
    rw [script_sign_low] at ha
    rw [script_sign_high] at hb
    exact ScriptLimit.exact_product h (script_sign_window A pos F k) (pos _) ha hb hc
  refine ⟨x,g.star lo lo ?_,g.times lo hi target ?_,
    fun k => (script_sign_window A pos F k).lo,fun k => (script_sign_window A pos F k).den,
    fun k => (script_sign_window A pos F k).positive,script_sign_replace lo (script_sign_low A pos F)⟩
  · intro k
    obtain ⟨a,_,_,ha,_,_,star,_⟩ := each k
    exact ⟨a,a,ha,ha,star⟩
  · intro k
    obtain ⟨a,b,c,ha,hb,hc,_,mul⟩ := each k
    exact ⟨a,b,c,ha,hb,hc,mul⟩

#print axioms script_sign_pred
#print axioms script_sign_modulus
#print axioms script_sign_replace
#print axioms script_sign_graph
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
