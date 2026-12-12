import NativeSamplingPositive

/-! A skew increment cannot turn one into any other root of unity.
The squared norm supplies a nonnegative factor in the completed field. -/
noncomputable section
set_option genInjectivity false
namespace Concise.NativeReturnObservations
open NativeCompletedScalarAlgebra
open NativeSampling (Nonneg nonneg_one nonneg_zero nonneg_not_neg_one)

private theorem norm_power (a : Scalar) (k : Nat) :
    (star a*a)^k = star (a^k)*a^k := by
  induction k with
  | zero =>
    change (1 : Scalar)=star 1*1
    rw [star_one]
    grind only
  | succ k ih =>
    rw [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_succ,ih,star_mul]
    grind only

private theorem power_excess {x : Scalar} (hx : Nonneg x) (n : Nat) :
    ∃ z, Nonneg z ∧ (1+x)^(n+1)=1+x*(1+z) := by
  induction n with
  | zero => exact ⟨0,nonneg_zero,by grind only⟩
  | succ n ih =>
    obtain ⟨z,hz,he⟩ := ih
    refine ⟨(1+z)*(1+x),(nonneg_one.add hz).mul (nonneg_one.add hx),?_⟩
    rw [Lean.Grind.Semiring.pow_succ,he]
    grind only

theorem skew_power (d : Scalar) (n : Nat) (hd : star d= -d) (he : (1+d)^(n+1)=1) :
    d=0 := by
  have h : (1+star d*d)^(n+1)=1 := by
    rw [show 1+star d*d=star (1+d)*(1+d) by rw [star_add,star_one,hd]; grind only,
      norm_power,he,star_one]
    grind only
  obtain ⟨z,hz,hp⟩ := power_excess (Nonneg.norm d) n
  have hne : 1+z≠0 := fun h₀ => nonneg_not_neg_one ((show z= -1 by grind only) ▸ hz)
  have hzero : star d*d=0 :=
    ((mul_eq_zero_iff (star d*d) (1+z)).mp (by grind only)).resolve_right hne
  exact ((mul_eq_zero_iff _ _).mp hzero).elim (fun _ => by grind only) id

end Concise.NativeReturnObservations
