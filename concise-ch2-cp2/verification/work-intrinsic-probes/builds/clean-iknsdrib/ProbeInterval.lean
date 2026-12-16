import ProbeWalk
import ProbeEnd
import ProbeDraw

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

namespace Probes
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- Only three columns, evaluated separately, will be used. -/
def Column (Q : X → X → Prop) (e f i : X) (b : Nat) :=
  ∃ F : X → X, ∀ (u : Fr) (x : X), u.le one → PointEncoded Q e f i u.code x →
    PointEncoded Q e f i (step b u).code (F x)

theorem column_of_table (h : Three Q e f i) (b : Nat) (g : X)
    (p : NegativeProbe Q e f i (coef b) g)
    (col : ∃ F : X → X, ∀ x, Seed.Dual Q e true x g (F x)) : Column Q e f i b := by
  obtain ⟨F,hF⟩ := col
  exact ⟨F,fun _ _ hu ex => draw_step h p hu ex (hF _)⟩

theorem columns_walk (h : Three Q e f i) (c₀ : Column Q e f i 0)
    (c₁ : Column Q e f i 1) (c₂ : Column Q e f i 2) :
    ∃ V : List Nat → X, ∀ w, PointEncoded Q e f i (walk w lo).code (V w) := by
  obtain ⟨A,a0⟩ := c₀
  obtain ⟨B,a1⟩ := c₁
  obtain ⟨C,a2⟩ := c₂
  obtain ⟨p,hp⟩ := encode h lo.code
  let run (k : Nat) := if k=0 then A else if k=1 then B else C
  refine ⟨fun w => List.foldr run p w, fun w => ?_⟩
  induction w with
  | nil => exact hp
  | cons k w ih =>
    have bound := walk_bound w lo_bound
    cases k with
    | zero => exact a0 _ _ bound ih
    | succ k =>
      cases k with
      | zero => exact a1 _ _ bound ih
      | succ k => exact a2 _ _ bound ih

theorem interval_limit (h : Three Q e f i) (sw : Sweep Q e)
    (c₀ : Column Q e f i 0) (c₁ : Column Q e f i 1) (c₂ : Column Q e f i 2)
    (A : Nat → Fr) (bounds : ∀ n, inside (A n))
    (fast : RapidCode Q e f (fun n => (A n).code)) :
    ∃ x, Flow.Tends Q e f i (fun n => (A n).code) x := by
  obtain ⟨V,g⟩ := columns_walk h c₀ c₁ c₂
  let w (n : Nat) := search (A n) (2*n.succ)
  exact near_real h sw fast (D:=fun n => (walk (w n) lo).code) (V:=fun n => V (w n))
    (fun n => search_near h (bounds n) n) (fun n => g _)

#print axioms Column
#print axioms column_of_table
#print axioms columns_walk
#print axioms interval_limit
end Probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
