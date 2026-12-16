import ActionClosure
import ActionFinite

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

/- Finite trees can have unrelated entries outside the tested depths.
   They agree on every word covered by both, even at the last level. -/
theorem overlap (h : Active K e f o) {m n : Nat} {V W : List Nat → X}
    (same : V []=W [])
    (p : ∀ w, w.length < m → K (V w) a (V (0::w)) ∧ K (V w) b (V (1::w)) ∧
      ∀ k, K (V w) c (V (Nat.succ (Nat.succ k)::w)))
    (q : ∀ w, w.length < n → K (W w) a (W (0::w)) ∧ K (W w) b (W (1::w)) ∧
      ∀ k, K (W w) c (W (Nat.succ (Nat.succ k)::w)))
    (w : List Nat) (i : w.length ≤ m) (j : w.length ≤ n) : V w=W w := by
  have r := ((ActionFrame.criterion K).mp h).1
  induction w with
  | nil => exact same
  | cons k l ih =>
    have eq := ih (Nat.le_of_lt i) (Nat.le_of_lt j)
    obtain ⟨u,v,t⟩ := p l i
    rw [eq] at u v t
    cases k with
    | zero => exact single r u (q l j).1
    | succ k =>
      cases k with
      | zero => exact single r v (q l j).2.1
      | succ k => exact single r (t k) ((q l j).2.2 k)

/- Finite existence is available for each depth. No compatibility
   promise is needed from a simultaneous selection of finite trees. -/
theorem assembly (h : Active K e f o) :
    Branches K ↔ ∀ x a b c, ∃ S : Nat → List Nat → X, ∀ n,
      S n []=x ∧ ∀ w, w.length < n →
        K (S n w) a (S n (0::w)) ∧ K (S n w) b (S n (1::w)) ∧
          ∀ k, K (S n w) c (S n (Nat.succ (Nat.succ k)::w)) := by
  constructor
  · intro trees x a b c
    obtain ⟨V,v,run⟩ := trees x a b c
    exact ⟨fun _ => V,fun _ => ⟨v,fun w _ => run w⟩⟩
  intro stages x a b c
  obtain ⟨S,p⟩ := stages x a b c
  refine ⟨fun w => S w.length w,(p 0).1,?_⟩
  intro w
  have eq := overlap h ((p w.length).1.trans (p w.length.succ).1.symm)
    (p w.length).2 (p w.length.succ).2 w (Nat.le_refl _) (Nat.le_succ _)
  change K (S w.length w) a (S w.length.succ (0::w)) ∧
    K (S w.length w) b (S w.length.succ (1::w)) ∧
    ∀ k, K (S w.length w) c (S w.length.succ (Nat.succ (Nat.succ k)::w))
  rw [eq]
  exact (p w.length.succ).2 w (Nat.le_refl _)

#print axioms overlap
#print axioms assembly

end ActionFrame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
