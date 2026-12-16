import IntrinsicRowsTable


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

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {E F O A B C J L P U V W : Y}

variable {L' : Y → Y → Y → Prop} {S : X → Prop} {T : Y → Prop}
variable (bd : Bridge Q R G) (kr : ir_carry G K L')
include bd kr

theorem ir_step_map (m : ∀ {x u}, G x u → (S x ↔ T u)) (dz : G z C) :
    Growth.Step K S z ↔ Growth.Step L' T C :=
  or_congr (m dz) (ir_carry_exists bd fun dx => ir_carry_exists bd fun dy =>
    and_congr (m dx) (and_congr (m dy) (kr dx dy dz)))

theorem ir_stage_map (n : Nat) (dx : G x A) :
    Growth.Stage K n x ↔ Growth.Stage L' n A := by
  induction n generalizing x A with
  | zero =>
    have b : Bridge (Links K) (Links L') G := ⟨bd.left,bd.right,ir_links_map bd kr⟩
    exact b.origin dx
  | succ _ ih => exact ir_step_map bd kr (fun dt => ih dt) dx

theorem ir_precedes_map (dx : G x A) (dy : G y B) :
    Range.Precedes K x y ↔ Range.Precedes L' A B :=
  ir_carry_exists bd fun da => ir_carry_exists bd fun db =>
    ir_carry_exists bd fun du => ir_carry_exists bd fun dv =>
      and_congr (kr dx dx da) (and_congr (kr dy dy db)
      (and_congr (kr du du da) (and_congr (kr dv dv db) (kr du dv da))))

theorem ir_hull_map (m : ∀ {x u}, G x u → (S x ↔ T u)) (dx : G x A) :
    Range.Hull K S x ↔ Range.Hull L' T A :=
  ir_carry_exists bd fun dy => and_congr (m dy) (ir_precedes_map bd kr dx dy)

theorem ir_generated_map (dx : G x A) :
    Range.Generated K x ↔ Range.Generated L' A :=
  exists_congr fun n => ir_hull_map bd kr (fun dt => ir_stage_map bd kr n dt) dx

theorem ir_fixed_map (m : ∀ {x u}, G x u → (S x ↔ T u)) :
    Range.Fixed K S ↔ Range.Fixed L' T :=
  and_congr (ir_carry_exists bd m) (ir_carry_all bd fun dx =>
    let h := ir_hull_map bd kr (S:=Growth.Step K S) (T:=Growth.Step L' T)
      (fun dt => ir_step_map bd kr m dt) dx
    ⟨fun f => (m dx).symm.trans (f.trans h),fun f => (m dx).trans (f.trans h.symm)⟩)

/-- A radially closed state cannot distinguish two names of a row. -/
theorem ir_push_fixed (v : Range.Fixed K S) :
    ∃ T, Range.Fixed L' T ∧ ∀ {x u}, G x u → (S x ↔ T u) := by
  let B := fun u => ∃ x, G x u ∧ S x
  have m : ∀ {x u}, G x u → (S x ↔ B u) := by
    intro x u dx
    refine ⟨fun a => ⟨x,dx,a⟩,?_⟩
    rintro ⟨y,dy,sy⟩
    obtain ⟨z,sz,pre⟩ := (v.2 _).mp sy
    obtain ⟨w,dz⟩ := bd.left z
    exact (v.2 _).mpr ⟨z,sz,(ir_precedes_map bd kr dx dz).mpr
      ((ir_precedes_map bd kr dy dz).mp pre)⟩
  exact ⟨B,(ir_fixed_map bd kr m).mp v,m⟩

theorem ir_unique_push (v : Range.Unique L') : Range.Unique K := by
  intro S T hs ht x
  obtain ⟨U,a,p⟩ := ir_push_fixed bd kr hs
  obtain ⟨V,b,q⟩ := ir_push_fixed bd kr ht
  obtain ⟨u,dx⟩ := bd.left x
  exact (p dx).trans ((v U V a b u).trans (q dx).symm)

theorem ir_unique_map : Range.Unique K ↔ Range.Unique L' :=
  ⟨ir_unique_push bd.flip (fun dx dy dz => (kr dx dy dz).symm),ir_unique_push bd kr⟩

#print axioms ir_step_map
#print axioms ir_stage_map
#print axioms ir_precedes_map
#print axioms ir_hull_map
#print axioms ir_generated_map
#print axioms ir_fixed_map
#print axioms ir_push_fixed
#print axioms ir_unique_push
#print axioms ir_unique_map
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
