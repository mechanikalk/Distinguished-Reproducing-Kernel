import ActionEntry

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
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace Driven
open ActionFrame
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


/- Two applications of the first probe put any starting value from
   the unit interval inside the narrower search interval. -/
theorem pad_inside {v : Fr} (hv : v.le one) : Probes.inside (step 0 (step 0 v)) := by
  have lower : lo.le (step 0 one) := by unfold Fr.le; decide
  have upper : (step 0 (step 0 one)).le hi := by unfold Fr.le; decide
  have h := step_bound 0 v
  have t := step_down 0 (Fr.refl one) hv
  exact ⟨Fr.trans lower (step_down 0 (Fr.refl one) h),Fr.trans (step_down 0 h t) upper⟩

theorem walk_pad (w : List Nat) (v : Fr) :
    walk (w ++ [0,0]) v = walk w (step 0 (step 0 v)) := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (step b) ih

theorem walk_span (w : List Nat) {v : Fr} (hv : Probes.inside v) :
    spans (walk w lo) (walk w hi) (walk w v) := by
  have h := Fr.trans hv.2 hi_bound
  rcases walk_direction w with up|down
  · exact .inl ⟨up h hv.1,up hi_bound hv.2⟩
  exact .inr ⟨down hi_bound hv.2,down h hv.1⟩

/- The image of the whole search interval is narrow. Both the target
   and the value reached from the padded seed lie between its endpoints. -/
theorem padded_mesh {u v : Fr} (hu : Probes.inside u) (hv : v.le one) (k : Nat) :
    let z := walk (search u (2*k) ++ [0,0]) v
    Mesh z u k ∧ Mesh u z k := by
  rw [walk_pad]
  have g := search_spans hu (2*k)
  have t := walk_span (search u (2*k)) (pad_inside hv)
  have s := walk_mesh (search u (2*k))
  dsimp only at s
  rw [search_length] at s
  rcases s with ⟨ab,wd⟩|⟨ba,wd⟩
  · obtain ⟨au,ub⟩ := ordered_span ab g
    obtain ⟨az,zb⟩ := ordered_span ab t
    have m := narrow_mesh ab wd
    exact ⟨mesh_left zb (mesh_right au m),mesh_left ub (mesh_right az m)⟩
  obtain ⟨bu,ua⟩ := ordered_span ba (Or.symm g)
  obtain ⟨bz,za⟩ := ordered_span ba (Or.symm t)
  have m := narrow_mesh ba wd
  exact ⟨mesh_left za (mesh_right bu m),mesh_left ua (mesh_right bz m)⟩

theorem padded_near (h : Three Q e f i) {u v : Fr} (hu : Probes.inside u) (hv : v.le one) (n : Nat) :
    NativeIncidenceDiagram.PointNear Q e f u.code (walk (search u (2*n.succ) ++ [0,0]) v).code n := by
  obtain ⟨b,a⟩ := padded_mesh hu hv n.succ
  apply Seed.Root.near_real h u.pos (Fr.pos _) a
  rw [Nat.mul_comm u.den]
  exact b

#print axioms pad_inside
#print axioms walk_pad
#print axioms walk_span
#print axioms padded_mesh
#print axioms padded_near

end Driven
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
