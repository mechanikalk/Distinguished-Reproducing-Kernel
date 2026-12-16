import PathMesh
import PathRun
import PathDense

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
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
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

variable {F : X → X → X}

theorem walk_join (w v : List Nat) (u : Fr) :
    walk (w ++ v) u = walk w (walk v u) := by
  induction w with
  | nil => rfl
  | cons k w ih => exact congrArg (Probes.step k) ih

theorem sampled_dense (h : Three Q e f i) (u : Fr) (hu : Probes.inside u) (n : Nat) :
    ∃ k, NativeIncidenceDiagram.PointNear Q e f u.code
      (walk (history drive k) lo).code n := by
  let w := search u (2*n.succ) ++ [0,0]
  obtain ⟨v,eq⟩ := universal w
  refine ⟨finish w,?_⟩
  rw [eq,walk_join]
  exact padded_near h hu (walk_bound v lo_bound) n

theorem one_path (whole : WholeComparison K) (g : RealizesKernel Q e f i K)
    (hx : PointEncoded Q e f i lo.code x)
    (ha : NegativeProbe Q e f i (coef 0) a)
    (hb : NegativeProbe Q e f i (coef 1) b)
    (hc : NegativeProbe Q e f i (coef 2) c)
    (run : Runs K x a b c) : Basis.Full Q e f i := by
  have h := g.1
  have sw := realized_sweep whole g
  have p := panel_of_three h
  have probe (n : Nat) : NegativeProbe Q e f i (coef n) (input a b c n) := by
    cases n with
    | zero => exact ha
    | succ k =>
      cases k with
      | zero => exact hb
      | succ k => exact hc
  obtain ⟨V,v,t⟩ := run
  refine dense_full h sw (fun n => (walk (history drive n) lo).code) V ?_ (sampled_dense h)
  intro n
  induction n with
  | zero => rw [v]; exact hx
  | succ n ih =>
    have cell := (p.dual_iff true _ _ _).mpr ((g.2 _ _ _).mp (t n))
    exact draw_step h (probe (drive n)) (walk_bound (history drive n) lo_bound) ih cell

#print axioms walk_join
#print axioms sampled_dense
#print axioms one_path

end Driven
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
