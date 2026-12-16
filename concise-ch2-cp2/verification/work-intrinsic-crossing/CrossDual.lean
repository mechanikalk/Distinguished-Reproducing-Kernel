import CrossForm

/-! Reproduce both signed tables from the crossing graphs.
The reciprocal sign uses the origin at a pole. -/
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

def CrossCube (Q : X → X → Prop) (e f a z : X) :=
  ∃ b, CrossMul Q e f a a b ∧ CrossMul Q e f b a z

def CrossDual (Q : X → X → Prop) (e f : X) (sign : Bool) (x y z : X) :=
  ∃ a, CrossForm Q e f sign x y a ∧
    if sign then CrossCube Q e f a z else ∃ d, CrossCube Q e f a d ∧
      ((Origin Q d ∧ Origin Q z) ∨ CrossMul Q e f d z e)

theorem cross_cube_iff (h : Three Q e f i) (sw : Sweep Q e) :
    CrossCube Q e f a z ↔ Seed.Cube Q e a z := by
  have p := panel_of_three h
  exact exists_congr fun _ => and_congr
    ((cross_mul_iff h sw).trans (p.times_iff _ _ _).symm)
    ((cross_mul_iff h sw).trans (p.times_iff _ _ _).symm)

theorem cross_dual_iff (h : Three Q e f i) (sw : Sweep Q e) {sign : Bool} :
    CrossDual Q e f sign x y z ↔ Seed.Dual Q e sign x y z := by
  have p := panel_of_three h
  refine exists_congr fun _ => and_congr
    ((cross_form_iff h sw).trans (p.form_iff _ _ _ _).symm) ?_
  cases sign
  · exact exists_congr fun _ => and_congr (cross_cube_iff h sw)
      (or_congr Iff.rfl ((cross_mul_iff h sw).trans (p.inverse_iff _ _).symm))
  exact cross_cube_iff h sw

theorem cross_reproduction (w : WholeComparison K) (g : RealizesKernel Q e f i K) :
    ∀ x y z, K x y z ↔ CrossDual (Links K) e f true x y z := by
  obtain ⟨_,rr,_⟩ := realization_marks w g
  have h := transfer_three g.1 (realizes_links g)
  exact fun x y z => (exact_graph rr (Q:=Links K) (fun _ _ => Iff.rfl) x y z).trans
    (cross_dual_iff h rr.spine.sweep).symm

#print axioms CrossCube
#print axioms CrossDual
#print axioms cross_cube_iff
#print axioms cross_dual_iff
#print axioms cross_reproduction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
