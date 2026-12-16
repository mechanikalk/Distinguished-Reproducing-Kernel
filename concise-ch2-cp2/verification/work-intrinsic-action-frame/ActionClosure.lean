import ActionWords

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

namespace ActionFrame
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

/- A single tree at one seed and three internal probes supplies
   every approximation used in the interval completeness proof. -/
theorem draws (g : RealizesKernel Q e f i K) (s : Branches K) :
    ∃ V : List Nat → X, ∀ w, PointEncoded Q e f i (walk w lo).code (V w) := by
  have h := g.1
  have p := panel_of_three h
  obtain ⟨a,ha⟩ := negative_probe h (coef 0)
  obtain ⟨b,hb⟩ := negative_probe h (coef 1)
  obtain ⟨c,hc⟩ := negative_probe h (coef 2)
  obtain ⟨x,hx⟩ := encode h lo.code
  obtain ⟨V,v,run⟩ := s x a b c
  have table {x y z} (k : K x y z) : Seed.Dual Q e true x y z :=
    (p.dual_iff true x y z).mpr ((g.2 x y z).mp k)
  refine ⟨V,fun w => ?_⟩
  induction w with
  | nil => rw [v]; exact hx
  | cons k w ih =>
    have bound := walk_bound w lo_bound
    cases k with
    | zero => exact draw_step h ha bound ih (table (run w).1)
    | succ k =>
      cases k with
      | zero => exact draw_step h hb bound ih (table (run w).2.1)
      | succ k => exact draw_step h hc bound ih (table ((run w).2.2 k))

theorem fills (w : WholeComparison K) (g : RealizesKernel Q e f i K) (s : Branches K) :
    Basis.Full Q e f i ∧ Flow.ClosedTable K := by
  have h := g.1
  have sw := realized_sweep w g
  obtain ⟨V,draw⟩ := draws g s
  have full : Basis.Full Q e f i := by
    apply (interval_iff h sw).mpr
    intro A bounds fast
    let word (n : Nat) := search (A n) (2*n.succ)
    exact near_real h sw fast (D:=fun n => (walk (word n) lo).code) (V:=fun n => V (word n))
      (fun n => search_near h (bounds n) n) (fun n => draw _)
  exact ⟨full,(closed_whole_realized.mpr ⟨_,_,_,_,g,full.limits⟩).1⟩

theorem closure (a : Active K e f o) (s : Branches K) :
    let P := Links K
    let p := (active_frame.mp a).1.diagonal.tests.1.geometry.spine
    let R := FlagPlane P e f
    let T := Table K (Flag.point (Q:=P) (e:=e) (f:=f))
    Conditions K e f o ∧ Flow.ClosedTable T ∧ WholeComparison T ∧
      ∃ j, Basis.Full R (east p) (north p) j ∧ RealizesKernel R (east p) (north p) j T := by
  intro P p R T
  have w := active_frame.mp a
  have r := (frame_returns.mp w).1
  obtain ⟨_,whole,j,g⟩ := paired_realization w
  obtain ⟨full,ct⟩ := fills whole g (flag_branches r s)
  exact ⟨conditions_iff.mpr ⟨w.1.diagonal.tests,exact_graph r (fun _ _ => Iff.rfl),j,full⟩,
    ct,whole,j,full,g⟩

theorem compare {T : Y → Y → Y → Prop} (a : Active K e f o) (s : Branches K)
    (b : Active T l j' q) (t : Branches T) :
    ∃ G : X → Y → Prop, (∀ x, ∃ u, G x u) ∧ (∀ u, ∃ x, G x u) ∧
      ∀ x y z a b c, G x a → G y b → G z c → (K x y z ↔ T a b c) :=
  unique_comparisons (closure a s).1 (closure b t).1

#print axioms draws
#print axioms fills
#print axioms closure
#print axioms compare

end ActionFrame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
