import GrowthBound

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PhaseGrowth
open ClaudeModel ClaudeModel.Fld Escape

/-- For d = k + 1 use
    d²(a²+b²) − (a−b)² = (k² + 2k)(a²+b²) + 2ab.
    The right side is a natural, hence a square in Ground. -/
theorem limited_fraction (x : Ground) (a b d : Nat) (hd : 0 < d)
    (val : num d*x = num a + -num b) : Limited x := by
  cases d with
  | zero => exact False.elim (Nat.lt_irrefl 0 hd)
  | succ k =>
    let n := a*a + b*b
    refine ⟨n,nat_ratio (a:=(k*k+(k+k))*n + (a*b + a*b)) (b:=(k+1)*(k+1))
      (Nat.mul_pos hd hd) ?_⟩
    rw [cast_mul]
    calc
      _ = num (k+1)*num (k+1)*num n + -(num (k+1)*x*(num (k+1)*x)) := by fring
      _ = _ := by
        rw [val]
        change (num k + 𝟙)*(num k + 𝟙)*num n + -((num a + -num b)*(num a + -num b)) = _
        unfold n
        rw [cast_add,cast_mul,cast_mul,cast_add,cast_mul,cast_add,cast_mul,
            cast_add,cast_add,cast_mul,cast_mul,cast_add,cast_mul]
        fring

#print axioms limited_fraction
end Concise.FieldModel.PhaseGrowth
