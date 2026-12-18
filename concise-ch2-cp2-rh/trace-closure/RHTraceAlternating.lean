import RHTraceMinors

set_option autoImplicit false
set_option genInjectivity false

noncomputable section
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TraceClosure
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open TracePivot

variable {X : Type} {Q M D P : X → X → Prop} {e o f : X}
variable {w : rw_marked Q e o f M D P} {a b c d : Scalar w}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}

local infix:50 " ≐ " => TracePivot.eqv
local infixl:65 " +ᵣ " => TracePivot.add
local infixl:65 " -ᵣ " => TracePivot.sub
local infixl:70 " *ᵣ " => TracePivot.mul

theorem signs_mul (n : Nat) (a b : Scalar w) :
    a *ᵣ signs n b ≐ signs n (a *ᵣ b) := by
  induction n with
  | zero => exact refl _
  | succ _ ih => exact chain (mul_sub _ _ _) (sc (zm _) ih)

theorem signs_diff (n : Nat) (a b : Scalar w) :
    signs n (a -ᵣ b) ≐ signs n a -ᵣ signs n b := by
  apply rev
  exact diff.mpr (chain (rev (signs_add n b (a -ᵣ b))) (signs_congr n (restore a b)))

theorem sign_step (n : Nat) (a b : Scalar w) :
    signs (n+1) a +ᵣ signs n b ≐ signs (n+1) (a -ᵣ b) := by
  apply rev
  apply diff.mpr
  exact chain (ac (signs_diff n a b) (acomm _ _)) (chain (rev (aa _ _ _))
    (chain (ac (chain (acomm _ _) (restore _ _)) (refl _)) (restore _ _)))

/-- The final term uses e₀ = 1. The nesting alternates the signs. -/
def alternating (u p : Nat → Scalar w) (m : Nat) : Scalar w :=
  Nat.rec (motive:=fun _ => (Nat → Scalar w) → Scalar w) (fun q => q 0)
    (fun n recu q => u (n+1) *ᵣ q 0 -ᵣ recu (fun i => q (i+1))) m p

variable (all : enumeration Q o I H) (A : ι → ι → Scalar w)
variable (r : List ι) (nd : r.Nodup)
include nd

theorem minor_convolution (p : Nat → Scalar w) (m : Nat) :
    convolution (coeff all A r) p m ≐ signs m (alternating (principal A r []) p m) := by
  induction m generalizing p with
  | zero => exact chain (mc (det_zero all A r nd) (refl _)) (mu _)
  | succ n ih =>
    have first := chain (mc (principal_coefficient A all r nd (n+1)) (refl (p 0)))
      (chain (mcomm _ _) (chain (signs_mul (n+1) (p 0) _) (signs_congr (n+1) (mcomm _ _))))
    exact chain (ac first (ih (fun i => p (i+1)))) (sign_step n _ _)

/-- Item 242 in terms of actual principal minors of A. -/
theorem newton_minors (cover : ∀ j, List.Mem j r) (m : Nat) :
    numeral w (m+1) *ᵣ principal A r [] (m+1) ≐
      alternating (principal A r []) (powers all A) m := by
  have id := coefficient_identity (matrix_newton all A r cover) m
  have step := chain (rev (sc (refl (zero w)) (minor_convolution all A r nd (powers all A) m)))
    (chain id (chain (mc (refl _) (principal_coefficient A all r nd (m+1)))
      (signs_mul (m+1) _ _)))
  exact signs_cancel (m+1) (rev step)

/-- Item 243. Each parenthesized subtraction flips the remaining signs. -/
theorem first_four (cover : ∀ j, List.Mem j r) :
    let u := principal A r []
    let p := powers all A
    u 1 ≐ p 0 ∧
    numeral w 2 *ᵣ u 2 ≐ u 1 *ᵣ p 0 -ᵣ p 1 ∧
    numeral w 3 *ᵣ u 3 ≐ u 2 *ᵣ p 0 -ᵣ (u 1 *ᵣ p 1 -ᵣ p 2) ∧
    numeral w 4 *ᵣ u 4 ≐ u 3 *ᵣ p 0 -ᵣ (u 2 *ᵣ p 1 -ᵣ (u 1 *ᵣ p 2 -ᵣ p 3)) := by
  intro u p
  have h := newton_minors all A r nd cover
  exact ⟨chain (rev (chain (mc (az (unit w)) (refl (u 1))) (mu _))) (h 0),h 1,h 2,h 3⟩

#print axioms signs_mul
#print axioms signs_diff
#print axioms sign_step
#print axioms alternating
#print axioms minor_convolution
#print axioms newton_minors
#print axioms first_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TraceClosure
