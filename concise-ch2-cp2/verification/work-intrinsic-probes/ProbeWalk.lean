import ProbeSearch
import ProbeMesh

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

theorem lo_bound : lo.le one := Nat.le_succ 1
theorem hi_bound : hi.le one := Nat.le_succ 3

theorem walk_mesh (w : List Nat) :
    let a := walk w lo
    let b := walk w hi
    (a.le b ∧ Narrow a b w.length) ∨ (b.le a ∧ Narrow b a w.length) := by
  induction w with
  | nil =>
    exact .inl ⟨Nat.le_add_right 4 2, Nat.le_add_right 30 6⟩
  | cons n w ih =>
    rcases ih with ⟨ab,s⟩|⟨ba,s⟩
    · have hb := walk_bound w hi_bound
      exact .inr ⟨step_down n hb ab,narrow_step n hb ab s⟩
    have ha := walk_bound w lo_bound
    exact .inl ⟨step_down n ha ba,narrow_step n ha ba s⟩

theorem search_mesh {u : Fr} (hu : inside u) (k : Nat) :
    let a := walk (search u (2*k)) lo
    Mesh a u k ∧ Mesh u a k := by
  have g := search_spans hu (2*k)
  have s := walk_mesh (search u (2*k))
  dsimp only at s
  rw [search_length] at s
  rcases s with ⟨ab,wd⟩|⟨ba,wd⟩
  · obtain ⟨au,ub⟩ := ordered_span ab g
    exact ⟨mesh_of_le au k,mesh_left ub (narrow_mesh ab wd)⟩
  obtain ⟨bu,ua⟩ := ordered_span ba (Or.symm g)
  exact ⟨mesh_right bu (narrow_mesh ba wd),mesh_of_le ua k⟩

theorem search_near (h : Three Q e f i) {u : Fr} (hu : inside u) (n : Nat) :
    NativeIncidenceDiagram.PointNear Q e f u.code (walk (search u (2*n.succ)) lo).code n := by
  obtain ⟨a,b⟩ := search_mesh hu n.succ
  apply Seed.Root.near_real h u.pos (Fr.pos _) b
  rw [Nat.mul_comm u.den]
  exact a

#print axioms lo_bound
#print axioms hi_bound
#print axioms walk_mesh
#print axioms search_mesh
#print axioms search_near
end Probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
