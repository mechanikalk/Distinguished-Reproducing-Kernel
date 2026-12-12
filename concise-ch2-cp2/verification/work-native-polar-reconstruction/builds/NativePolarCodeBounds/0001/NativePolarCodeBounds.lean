import NativePolarCodeCoverage

/-! A strict radius test on two integer certificates. Both denominators
are positive by construction, so clearing their squares preserves the
strict inequality even for unreduced representatives. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram.GaussianCode
open NativeCauchyScalarCompleteness (radius)
open NativeGaussianRational (norm)

def Near (c d : GaussianCode) (n : Nat) : Prop :=
  let x := c.re*d.D-d.re*c.D
  let y := c.im*d.D-d.im*c.D
  let q := c.D*d.D
  (x*x+y*y)*((n : Int)+1)<q*q

instance decidableNear (c d : GaussianCode) (n : Nat) : Decidable (Near c d n) := by
  unfold Near
  infer_instance

private theorem cross (c d : GaussianCode) (a b : Int) :
    ((a*d.D-b*c.D : Int) : Rat) =
      ((a : Rat)/((c.den : Rat)+1)+ -((b : Rat)/((d.den : Rat)+1)))*((c.D*d.D : Int) : Rat) := by
  rw [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_mul,← c.cast_D,← d.cast_D]
  have h₁ : (a : Rat)/(c.D : Rat)*(c.D : Rat)=(a : Rat) :=
    Rat.div_mul_cancel (Rat.ne_of_gt c.pos_D)
  have h₂ : (b : Rat)/(d.D : Rat)*(d.D : Rat)=(b : Rat) :=
    Rat.div_mul_cancel (Rat.ne_of_gt d.pos_D)
  grind only

theorem near_iff (c d : GaussianCode) (n : Nat) :
    Near c d n ↔ norm (c.value-d.value)<radius n := by
  let x := c.re*d.D-d.re*c.D
  let y := c.im*d.D-d.im*c.D
  let q := c.D*d.D
  have hx : (x : Rat)=(c.value-d.value).re*(q : Rat) := cross c d c.re d.re
  have hy : (y : Rat)=(c.value-d.value).im*(q : Rat) := cross c d c.im d.im
  have he : ((x*x+y*y : Int) : Rat)=norm (c.value-d.value)*((q : Rat)*(q : Rat)) := by
    rw [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_mul,hx,hy]
    unfold norm
    grind only
  have hq : (0 : Rat)<(q : Rat) := by
    rw [show q=c.D*d.D from rfl,Rat.intCast_mul]
    exact Rat.mul_pos c.pos_D d.pos_D
  have hn : (0 : Rat)≤(n : Rat) := Rat.natCast_nonneg
  have hp : (0 : Rat)<(n : Rat)+1 := by grind
  change (x*x+y*y)*((n : Int)+1)<q*q ↔ _
  rw [← Rat.intCast_lt_intCast,Rat.intCast_mul,Rat.intCast_mul q q,he,
    Rat.intCast_add,Rat.intCast_natCast,Rat.intCast_one,radius,Rat.lt_div_iff hp]
  rw [← Rat.mul_lt_mul_right (Rat.mul_pos hq hq) (a := norm (c.value-d.value)*((n : Rat)+1)) (b := 1)]
  grind only

/-- The boundary is excluded, including for two distinct denominators. -/
theorem near_checks :
    Near ⟨-1,1,1⟩ ⟨0,2,3⟩ 2 ∧ ¬ Near ⟨-1,1,1⟩ ⟨0,2,3⟩ 3 ∧
    Near ⟨-1,1,1⟩ ⟨-2,2,3⟩ 999 := by decide

#print axioms Near
#print axioms decidableNear
#print axioms near_iff
#print axioms near_checks
end Concise.NativeIncidenceDiagram.GaussianCode
