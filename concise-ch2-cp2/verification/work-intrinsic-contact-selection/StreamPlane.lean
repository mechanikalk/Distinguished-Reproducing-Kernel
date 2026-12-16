import StreamTransport
import StreamInverse

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionLimit
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)
open SectionBalance
variable {r s f g j l₁ l₂ : Nat → F}

open CycleForms PhaseGrowth
variable {X Y Z W : Nat → Pt F}

/-- Both coordinates allow independent late indices. -/
def PlaneTail (X Y : Nat → Pt F) :=
  JointTail (fun n => (X n).1) (fun n => (Y n).1) ∧
  JointTail (fun n => (X n).2) (fun n => (Y n).2)

theorem tail_scaled (hg : JointTail f g) (xy : PlaneTail X Y) :
    PlaneTail (fun n => sm (f n) (X n)) (fun n => sm (g n) (Y n)) :=
  ⟨tail_mul hg xy.1,tail_mul hg xy.2⟩

theorem pair_tail (xy : PlaneTail X Y) (zw : PlaneTail Z W) :
    JointTail (fun n => h (X n) (Z n)) (fun n => h (Y n) (W n)) :=
  tail_add (tail_mul xy.1 (tail_star zw.1)) (tail_mul xy.2 (tail_star zw.2))

theorem tail_cubic (hg : JointTail f g) :
    JointTail (fun n => cu (f n)) (fun n => cu (g n)) :=
  tail_mul (tail_mul hg hg) hg

theorem tail_half_turn (sq : JointTail (fun n => f n*f n) (fun _ => -𝟙))
    (xy : PlaneTail X Y) :
    PlaneTail (fun n => sm (f n) (sm (f n) (X n))) (fun n => sm (-𝟙) (Y n)) := by
  exact ⟨tail_replace (tail_mul sq xy.1) (fun n => mulA _ _ _) (fun _ => rfl),
    tail_replace (tail_mul sq xy.2) (fun n => mulA _ _ _) (fun _ => rfl)⟩

/-- One and the same scalar on both slots, on arbitrary Cauchy inputs. -/
theorem tail_isometry (norm : JointTail (fun n => f n*(f n)†) (fun _ => 𝟙))
    (xy : PlaneTail X Y) (zw : PlaneTail Z W) :
    JointTail (fun n => h (sm (f n) (X n)) (sm (f n) (Z n)))
      (fun n => h (Y n) (W n)) := by
  apply tail_replace (tail_mul norm (pair_tail xy zw))
  · intro n
    dsimp only
    rw [h_sm_left,h_sm_right,mulA]
  exact fun _ => one_mul _

theorem tail_both_cubics (norm : JointTail (fun n => f n*(f n)†) (fun _ => 𝟙))
    (xy : PlaneTail X Y) (zw : PlaneTail Z W) :
    PlaneTail (fun n => compactPoint (sm (f n) (X n)) (sm (f n) (Z n)))
      (fun n => compactPoint (Y n) (W n)) ∧
    JointTail (fun n => kkMinus (up (sm (f n) (X n))) (up (sm (f n) (Z n))))
      (fun n => kkMinus (up (Y n)) (up (W n))) := by
  have id := tail_isometry norm xy zw
  refine ⟨⟨tail_cubic (tail_add (tail_const 𝟙) id),tail_const 𝟘⟩,?_⟩
  apply tail_replace (tail_cubic (tail_add (tail_const 𝟙) (tail_neg id)))
  · intro n
    unfold kkMinus
    rw [hyperbolic_chart]
  intro n
  unfold kkMinus
  rw [hyperbolic_chart]

/-- The negative chart is an inverse. Uniform separation from its pole
    suffices for changing the two representatives independently. -/
theorem tail_chart (hg : JointTail f g) (ht : Cone t) (nt : t≠𝟘)
    (bound : ∃ m : Nat, ∀ i, m ≤ i → Cone (f i*(f i)† + -t) ∧ Cone (g i*(g i)† + -t)) :
    JointTail (fun n => chartInv (f n)) (fun n => chartInv (g n)) := by
  have inv := (tail_inverse hg ht nt bound).1
  exact tail_mul (tail_mul hg inv) inv

#print axioms PlaneTail
#print axioms tail_scaled
#print axioms pair_tail
#print axioms tail_cubic
#print axioms tail_half_turn
#print axioms tail_isometry
#print axioms tail_both_cubics
#print axioms tail_chart
end Concise.FieldModel.SectionLimit
