import NativeReturnLoop

/-! Dimension is already forced on the first returned profile. There is
no hypothesis here that the entering kernel is stationary or canonical. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeReturnObservations
open NativeSelection NativeCompletedScalarAlgebra
variable {m : Nat}

def First (u v : Vec m) (k : ChartKernel true m) : Prop :=
  pull u v k=canonical true m ∧ samples u v (pull u v k)

theorem response_norm (u v : Vec m) :
    kernel true (generator u v (generator u v u)) u=0 ↔
      overlap (generator u v u) (generator u v u)=1 := by
  change (1+overlap (generator u v (generator u v u)) u)^(m+1)=0 ↔ _
  rw [power_zero,generator_skew]
  grind only

theorem readings_iff (u v : Vec m) :
    Readings u v ↔ generatorTrace u v=0 ∧ overlap (generator u v u) (generator u v u)=1 := by
  unfold Readings
  rw [response_norm]
  change (1+overlap (generator u v u) u)^(m+1)=1 ∧ _ ↔ _
  constructor
  · rintro ⟨h₁,h₂⟩
    have hn : overlap u u≠0 := by
      intro hz
      have ha : generator u v u=smul (overlap u v+pairTrace u v) u := by
        funext i
        unfold generator smul
        rw [hz]
        grind only
      rw [ha,overlap_scale,hz] at h₂
      exact zero_ne_one (by grind only)
    have hs : star (overlap (generator u v u) u)= -overlap (generator u v u) u := by
      rw [overlap_star,generator_skew]
      grind only
    have hz := skew_power _ _ hs h₁
    rw [anchor_response] at hz
    have hp := ((mul_eq_zero_iff _ _).mp hz).resolve_right hn
    have ht : (2 : Scalar)≠0 := NativeCauchyScalars.cast_nat_ne_zero (n:=2) (by decide)
    have hb := ((mul_eq_zero_iff _ _).mp hp).resolve_left ht
    rw [trace_formula,hb]
    exact ⟨by grind only,h₂⟩
  · rintro ⟨ht,h₂⟩
    rw [anchor_response,balanced u v ht,show (1 : Scalar)+2*0*overlap u u=1 by grind only,
      Lean.Grind.Semiring.one_pow]
    exact ⟨rfl,h₂⟩

theorem no_collapse (u v : Vec m) (k : ChartKernel true m) (hk : pull u v k=canonical true m)
    (x : Vec m) (hx : generator u v x=zeroVec m) : x=zeroVec m := by
  apply Classical.byContradiction
  intro h
  obtain ⟨q,y,_,_,hn⟩ := separating_probe true x h
  have he (z : Vec m) : k (probe (generator u v z)) (probe (generator u v y))=kernel true z y :=
    congrFun (congrFun hk (probe z)) (probe y)
  have hz : generator u v (zeroVec m)=zeroVec m := by
    funext i
    simp only [generator,overlap_zero,zeroVec]
    grind only
  have hs : smul (rat q) (zeroVec m)=zeroVec m := by
    funext i
    unfold smul zeroVec
    grind only
  apply hn
  rw [← he,generator_smul,hx,hs,← hz,he,kernel_zero]

theorem first_dimension {u v : Vec m} {k : ChartKernel true m} (h : First u v k) : m=2 := by
  obtain ⟨hk,hs⟩ := h
  rw [hk] at hs
  obtain ⟨ht,hn⟩ := (readings_iff u v).mp hs
  match m with
  | 0 => exact False.elim (zero_ne_one hn)
  | 1 =>
    rw [null_in_one u v ht,overlap_zero] at hn
    exact False.elim (zero_ne_one hn)
  | 2 => rfl
  | n+3 =>
    obtain ⟨x,hx,he⟩ := null_above_two n u v ht
    exact False.elim (hx (no_collapse u v k hk x he))

def OnFirst (m : Nat) := ∃ (u v : Vec m) (k : ChartKernel true m), First u v k
def Repeated (m : Nat) := ∃ (u v : Vec m) (k : ChartKernel true m), Loop u v k

theorem onFirst_iff (m : Nat) : OnFirst m ↔ m=2 := by
  constructor
  · rintro ⟨_,_,_,h⟩
    exact first_dimension h
  · intro he
    obtain ⟨u,v,k,h⟩ := (dimension_iff m).mpr he
    exact ⟨u,v,k,h.1,h.2.2⟩

end Concise.NativeReturnObservations
