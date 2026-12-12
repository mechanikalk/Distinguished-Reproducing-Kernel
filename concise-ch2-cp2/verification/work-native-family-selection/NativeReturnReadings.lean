import NativeReturnGenerator
import NativeSkewPower

/-! Two scalar readings on one compact orbit. The formula for the
second follows by moving one generator across the overlap and then
using the return at the opposite point. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeReturnObservations
open NativeSelection NativeCompletedScalarAlgebra
variable {m : Nat}

def Readings (u v : Vec m) : Prop :=
  kernel true (generator u v u) u=1 ∧
  kernel true (generator u v (generator u v u)) u=0

theorem power_zero (z : Scalar) (n : Nat) : z^(n+1)=0 ↔ z=0 := by
  induction n with
  | zero =>
    rw [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_zero]
    grind only
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ,mul_eq_zero_iff,ih,or_self]

theorem second_response (u v : Vec m) (h : Returns true u v) :
    kernel true (generator u v (generator u v u)) u=(1-overlap u u)^(m+1) := by
  have he := h (smul (-1) u) u (.inl rfl) (.inl rfl)
  rw [generator_smul] at he
  change (1+overlap (smul (-1) _) _)^(m+1)=(1+overlap (smul (-1) _) _)^(m+1) at he
  rw [overlap_smul_left,overlap_smul_left] at he
  change (1+overlap (generator u v (generator u v u)) u)^(m+1)=_
  rw [generator_skew]
  have hi (z : Scalar) : -1*z= -z := by grind only
  rw [hi,hi] at he
  exact he

theorem first_response (u v : Vec m) (hu : overlap u u=1) :
    kernel true (generator u v u) u=1 ↔ generatorTrace u v=0 := by
  change (1+overlap (generator u v u) u)^(m+1)=1 ↔ _
  constructor
  · intro h
    have hs : star (overlap (generator u v u) u)= -overlap (generator u v u) u := by
      rw [overlap_star,generator_skew]
      grind only
    have hz := skew_power _ _ hs h
    rw [anchor_response,hu] at hz
    have ht : (2 : Scalar)≠0 := NativeCauchyScalars.cast_nat_ne_zero (n:=2) (by decide)
    have hp := ((mul_eq_zero_iff 2 (pairTrace u v)).mp (by grind only)).resolve_left ht
    rw [trace_formula,hp]
    grind only
  · intro h
    rw [anchor_response,balanced u v h,show (1 : Scalar)+2*0*overlap u u=1 by grind only,
      Lean.Grind.Semiring.one_pow]

theorem calibration_iff (u v : Vec m) (h : Returns true u v) :
    Readings u v ↔ overlap u u=1 ∧ generatorTrace u v=0 := by
  unfold Readings
  rw [second_response _ _ h,power_zero]
  constructor
  · rintro ⟨h₁,h₂⟩
    have hu : overlap u u=1 := by grind only
    exact ⟨hu,(first_response _ _ hu).mp h₁⟩
  · rintro ⟨hu,ht⟩
    exact ⟨(first_response _ _ hu).mpr ht,by grind only⟩

theorem joint_by_readings (u v : Vec m) :
    (Admits true u v ∧ Readings u v) ↔ Joint u v := by
  rw [joint_iff true]
  constructor
  · rintro ⟨ha,h⟩
    have hc := (calibration_iff u v ((admits_iff _ _ _).mp ha).2).mp h
    exact ⟨hc.1,hc.2,ha⟩
  · rintro ⟨hu,ht,ha⟩
    exact ⟨ha,(calibration_iff u v ((admits_iff _ _ _).mp ha).2).mpr ⟨hu,ht⟩⟩

end Concise.NativeReturnObservations
