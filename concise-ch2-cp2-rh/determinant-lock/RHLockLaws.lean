import RHLockProduct
import RHLockBridge

set_option autoImplicit false
set_option genInjectivity false

noncomputable section
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open TracePivot

variable {X : Type} {Q M D P : X → X → Prop} {e o f : X}
variable {w : rw_marked Q e o f M D P}

local infix:50 " ≐ " => TracePivot.eqv
local infixl:65 " +ᵣ " => TracePivot.add
local infixl:70 " *ᵣ " => TracePivot.mul

/-- The field laws, quadratic basis and the two standard Hermitian forms
    are verified in the finite example, alongside its precise image. -/
def finite_example :=
  (Four.z ≠ Four.u ∧
    (∀ x y, four.add x y = four.add y x) ∧
    (∀ x y t, four.add (four.add x y) t = four.add x (four.add y t)) ∧
    (∀ x, four.add x x = Four.z) ∧
    (∀ x y, four.sub x y = four.add x y) ∧
    (∀ x, x ≠ Four.z → four.mul x (four.bar x) = Four.u ∧ four.mul (four.bar x) x = Four.u) ∧
    (∀ x y, four.bar (four.add x y) = four.add (four.bar x) (four.bar y)) ∧
    (∀ x, four.bar x = four.mul x x) ∧
    (∀ x, four.bar x = x ↔ x = Four.z ∨ x = Four.u) ∧
    (∀ x, ∃ p q : Four, four.bar p = p ∧ four.bar q = q ∧
      four.add p (four.mul q Four.a) = x ∧
      ∀ r s : Four, four.bar r = r → four.bar s = s →
        four.add r (four.mul s Four.a) = x → r = p ∧ s = q) ∧
    (∀ x : Four, x = .z ∨ x = .u ∨ x = .a ∨ x = .b)) ∧
  (∀ plus : Four → Four → Four, (∀ x, plus x .z = x) →
    (∀ x y, plus x y = plus y x) → (∀ x y t, plus x y = plus x t → y = t) →
    (∃ x, plus .u x = .z) →
    (∀ x y t, fourMul x (plus y t) = plus (fourMul x y) (fourMul x t)) →
    ∀ x y, plus x y = fourAdd x y) ∧
  ((∀ x y, four.bar (pairing four (space four) (eye3 four) x y) =
      pairing four (space four) (eye3 four) y x) ∧
    (∀ x y, four.bar (pairing four (plane four) (eye2 four) x y) =
      pairing four (plane four) (eye2 four) y x) ∧
    (∀ x, (∀ y, pairing four (space four) (eye3 four) x y = Four.z) → ∀ idx, x idx = Four.z) ∧
    (∀ y, (∀ x, pairing four (space four) (eye3 four) x y = Four.z) → ∀ idx, y idx = Four.z) ∧
    (∀ x, (∀ y, pairing four (plane four) (eye2 four) x y = Four.z) → ∀ idx, x idx = Four.z) ∧
    (∀ y, (∀ x, pairing four (plane four) (eye2 four) x y = Four.z) → ∀ idx, y idx = Four.z)) ∧
  (∀ H G, map_laws four H G) ∧
  (∀ i H G, (∃ A B, fibre four H G A B i) ↔ i ≠ .z) ∧
  (∀ H G A B, locked four H G (A,B) →
    ((∃ U V t, source four H G U V t ∧ equal four (phi four U V t).1 A ∧
      equal four (phi four U V t).2 B) ↔ det3 four A = Four.u)) ∧
  (∃ A B, locked four (eye3 four) (eye2 four) (A,B) ∧ det3 four A = Four.a ∧
      ¬ ∃ U V t, source four (eye3 four) (eye2 four) U V t ∧
        equal four (phi four U V t).1 A ∧ equal four (phi four U V t).2 B)

theorem finite_verified : finite_example :=
  ⟨four_field,only_addition,four_standard,determinant_lock four,
    four_parameter,fun _ _ _ _ => four_image_iff,four_obstruction⟩

/-- The generic calculation and both specializations. The encoding
    covers zero and every cube root on the recovered axis. -/
def lock_laws (w : rw_marked Q e o f M D P) :=
  (∀ (K : Type) (R : Ops K) H G, map_laws R H G) ∧
  (∀ H G, map_laws (recovered w) H G) ∧
  (∀ (x : Scalar w) H G, (∃ A B, fibre (recovered w) H G A B x) ↔
    ∀ z, x.name z → MuSix Q e o z) ∧
  finite_example ∧
  (∃ F : Four → Scalar w, encodes F) ∧
  (∀ F G : Four → Scalar w, encodes F → encodes G →
    (∀ i, F i ≐ G i) ∨ (∀ i, F i ≐ G (four.bar i))) ∧
  (∀ F : Four → Scalar w, encodes F → ∀ i H G J L,
    (∃ A B, fibre four H G A B i) ↔
      ∃ z U V, fibre (recovered w) J L U V z ∧ square (recovered w) z ≐ F i) ∧
  ∀ F : Four → Scalar w, encodes F → ∀ i, i ≠ .z → ∀ H G,
    ∃ a b : Scalar w, (¬ a ≐ b) ∧ (a +ᵣ b ≐ zero w) ∧
      ∀ t, ((∃ U V, fibre (recovered w) H G U V t) ∧ (t *ᵣ t ≐ F i)) ↔ (t ≐ a) ∨ (t ≐ b)

theorem lock_all (w : rw_marked Q e o f M D P) : lock_laws w :=
  ⟨fun _ => determinant_lock,determinant_lock (recovered w),axis_parameter,
    finite_verified,recovered_four w,fun _ _ => orientation,
    fun _ => kernel_bridge,fun _ => two_lifts⟩

#print axioms finite_example
#print axioms finite_verified
#print axioms lock_laws
#print axioms lock_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock
