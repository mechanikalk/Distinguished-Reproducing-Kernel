import ReturnCubicLineRootIdentity
import ReturnCubicLineRootScan
import ReturnCubicLineAlgebra
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.FieldModel Concise.FieldModel.Base
open Concise.FieldModel.Ordered

variable {F : Type} [Base F]

/-- For a scalar x, if n² = x³ then n/x is a square root of x.
    The total inverse also gives the correct result at zero. -/
theorem cu_root_scalar (a n : F) (h : n*n = a*a*a) :
    (n*Base.inv a)*(n*Base.inv a) = a := by
  cases Base.dec a Base.zero with
  | isTrue e => rw [e,Base.inv_zero,mul_zero,mul_zero]
  | isFalse e =>
    calc
      _ = n*n * (Base.inv a * Base.inv a) := by bring_nf
      _ = a*a*a * (Base.inv a * Base.inv a) := by rw [h]
      _ = a * (a*Base.inv a) * (a*Base.inv a) := by bring_nf
      _ = a := by rw [mulI e,mul1,mul1]

theorem cu_root_is_scalar (x : F × F × F) (s : F)
    (z : cu_root_den x s = cu_scalar Base.zero) : x = cu_scalar x.1 := by
  apply cu_ext
  · rfl
  · exact (add0 x.2.1).symm.trans (congrArg (fun u => u.2.1) z)
  exact (add0 x.2.2).symm.trans (congrArg (fun u => u.2.2) z)

/-- Recover a possible root from a proposed trace and norm.
    A vanishing denominator forces x itself to be scalar. -/
def cu_root_trial (x : F × F × F) (n s : F) : F × F × F :=
  if cu_root_den x s = cu_scalar Base.zero then
    cu_scalar (n*Base.inv x.1)
  else
    cu_mul (cu_root_num x n s) (cu_inv (cu_root_den x s))

theorem cu_root_recover (h : cb_missing F) (y : F × F × F) :
    let x := cu_mul y y
    let z := cu_root_trial x (cu_norm y) (cu_root_trace y)
    cu_mul z z = x := by
  intro x z
  unfold z cu_root_trial
  cases cu_root_equal (cu_root_den x (cu_root_trace y)) (cu_scalar Base.zero) with
  | isTrue zero =>
    have sc := cu_root_is_scalar x (cu_root_trace y) zero
    have eq : cu_norm y * cu_norm y = x.1*x.1*x.1 :=
      (cu_norm_mul y y).symm.trans ((congrArg cu_norm sc).trans (cu_norm_scalar x.1))
    rw [if_pos zero,cu_scalar_mul,cu_root_scalar _ _ eq]
    exact sc.symm
  | isFalse nonzero =>
    have recover : cu_mul (cu_root_num x (cu_norm y) (cu_root_trace y))
        (cu_inv (cu_root_den x (cu_root_trace y))) = y := by
      have ch : cu_root_num x (cu_norm y) (cu_root_trace y) =
          cu_mul y (cu_root_den x (cu_root_trace y)) := cu_root_characteristic y
      rw [ch,cu_mul_assoc,cu_mul_inv h _ nonzero,cu_mul_one]
    rw [if_neg nonzero,recover]

theorem cu_root_neg_square (y : F × F × F) :
    cu_mul (cu_neg y) (cu_neg y) = cu_mul y y := by
  apply cu_ext <;> bring_nf [cu_mul,cu_neg]

/-- It suffices to test one sign of the norm square root. Replacing y by −y
    reverses its cubic norm and preserves its square. -/
theorem cu_root_sign (x y : F × F × F) (n : F)
    (hy : cu_mul y y = x) (hn : n*n = cu_norm x) :
    ∃ z, cu_mul z z = x ∧ cu_norm z = n := by
  have sq := (cu_norm_mul y y).symm.trans ((congrArg cu_norm hy).trans hn.symm)
  rcases Quadratic.same_square sq with e|e
  · exact ⟨y,hy,e⟩
  exact ⟨cu_neg y,(cu_root_neg_square y).trans hy,by rw [cu_norm_neg,e,neg_neg]⟩

#print axioms cu_root_scalar
#print axioms cu_root_is_scalar
#print axioms cu_root_trial
#print axioms cu_root_recover
#print axioms cu_root_neg_square
#print axioms cu_root_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
