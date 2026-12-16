import EscapeWindow

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
namespace Escape

noncomputable def den : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 2 (fun _ d => 4 * d)

noncomputable def leftEnd (pick : Nat → Nat → Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun n p => 4 * p + pick n p)

theorem den_step (n : Nat) : den (n+1) = 4 * den n := rfl

theorem left_step (pick : Nat → Nat → Nat) (n : Nat) :
    leftEnd pick (n+1) = 4 * leftEnd pick n + pick n (leftEnd pick n) := rfl

theorem den_big (n : Nat) : n+1 < den n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    change n+1+1 < 4 * den n
    have pos : 0 < den n := Nat.lt_trans (Nat.succ_pos _) ih
    apply Nat.lt_of_le_of_lt ih
    have s := Nat.mul_lt_mul_of_pos_right (show 1 < 4 from Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)) pos
    rw [Nat.one_mul] at s
    exact s

theorem den_pos (n : Nat) : 0 < den n := Nat.lt_trans (Nat.succ_pos _) (den_big n)

noncomputable def sample (pick : Nat → Nat → Nat) (n : Nat) : Ground :=
  Fld.inv (num (den n)) * num (leftEnd pick n)

theorem sample_num (pick : Nat → Nat → Nat) (n : Nat) :
    num (den n)*sample pick n = num (leftEnd pick n) := by
  unfold sample
  rw [← mulA,mulI (cast_pos (den_pos n)),one_mul]

noncomputable def offset (pick : Nat → Nat → Nat) (n : Nat) (x : Ground) :=
  num (den n) * x + -num (leftEnd pick n)

theorem nested_step (pick : Nat → Nat → Nat) (n : Nat) (x : Ground) :
    num 4 * offset pick n x = num (pick n (leftEnd pick n)) + offset pick (n+1) x := by
  unfold offset
  rw [den_step,left_step,cast_add,cast_mul,cast_mul]
  fring

theorem nested (pick : Nat → Nat → Nat) (cap : ∀ n a, pick n a ≤ 3)
    {n r : Nat} (le : n ≤ r) : Interval (offset pick n (sample pick r)) := by
  have inside (j k : Nat) : Interval (offset pick j (sample pick (j+k))) := by
    induction k generalizing j with
    | zero =>
      unfold offset
      rw [Nat.add_zero, sample_num,addN]
      exact interval_zero
    | succ k ih =>
      rw [show j+k.succ=j.succ+k from (Nat.succ_add j k).symm]
      exact interval_step (ih (j+1)) (cap j _) (nested_step pick j _)
  have h := inside n (r-n)
  rw [Rational.N.add_sub_of_le le] at h
  exact h

#print axioms den
#print axioms leftEnd
#print axioms den_big
#print axioms den_pos
#print axioms sample
#print axioms sample_num
#print axioms offset
#print axioms nested_step
#print axioms nested
end Escape
end Concise.FieldModel
