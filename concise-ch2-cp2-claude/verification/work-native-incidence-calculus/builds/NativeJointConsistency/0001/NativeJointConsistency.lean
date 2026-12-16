import NativeSevenAssignments

/-! Three elementary checks on a Boolean solution. The first two follow
from the dimension predicates alone. The last specializes a universal
incidence at slope one. Each check is necessary with the others fixed. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeJointConsistency
open NativeIncidenceClaims NativeGeometricClaims NativeGateUpdate

def distinctDimensions (b : Nat → Bool) := b nonempty || b notOne
def upperAlternative (b : Nat → Bool) := b notOne || b bounded
def specializes (b : Nat → Bool) := !(b lineZero) || b incident
def consistent (b : Nat → Bool) := distinctDimensions b && upperAlternative b && specializes b

theorem necessary {b : Nat → Bool} (h : Realized b) : consistent b=true := by
  obtain ⟨m,u,v,P,hb⟩ := h
  have h₁ : b nonempty=true ↔ m≠0 := hb nonempty
  have h₂ : b notOne=true ↔ m≠1 := hb notOne
  have h₃ : b bounded=true ↔ m≤2 := hb bounded
  have hs : b lineZero=true → b incident=true := fun hl =>
    (hb incident).mpr (((hb lineZero).mp hl) 1)
  unfold consistent distinctDimensions upperAlternative specializes
  simp only [Bool.and_eq_true,Bool.or_eq_true,h₁,h₂,h₃,Bool.not_eq_true]
  exact ⟨⟨by omega,by omega⟩,by cases h : b lineZero with
    | true => exact .inr (hs h)
    | false => exact .inl rfl⟩

theorem unique (b : Nat → Bool) :
    (update theory [] b=b ∧ consistent b=true) ↔ b=fullBits := by
  constructor
  · rintro ⟨hf,hc⟩
    have ht : (seven.filter consistent).length=1 := by decide
    have hfull : fullBits ∈ seven.filter consistent :=
      List.mem_filter.mpr ⟨(exactly_seven.2.2 _).mp full_fixed,by decide⟩
    have hb : b ∈ seven.filter consistent :=
      List.mem_filter.mpr ⟨(exactly_seven.2.2 _).mp hf,hc⟩
    obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp ht
    rw [ha] at hfull hb
    exact (List.mem_singleton.mp hb).trans (List.mem_singleton.mp hfull).symm
  · rintro rfl
    exact ⟨full_fixed,by decide⟩

theorem sufficient {b : Nat → Bool} (hf : update theory [] b=b) :
    consistent b=true ↔ Realized b :=
  ⟨fun hc => ((only_realized _).mpr ((unique _).mp ⟨hf,hc⟩)).2,necessary⟩

def Misses (p q r : (Nat → Bool) → Bool) : Prop :=
  ∃ b, update theory [] b=b ∧ p b=false ∧ q b=true ∧ r b=true

private theorem misses (p q r : (Nat → Bool) → Bool)
    (h : seven.any (fun b => !(p b) && q b && r b)=true) : Misses p q r := by
  obtain ⟨b,hb,hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,Bool.not_eq_true] at hc
  exact ⟨b,(exactly_seven.2.2 b).mpr hb,hc.1.1,hc.1.2,hc.2⟩

theorem independent :
    Misses distinctDimensions upperAlternative specializes ∧
    Misses upperAlternative distinctDimensions specializes ∧
    Misses specializes distinctDimensions upperAlternative :=
  ⟨misses _ _ _ (by decide),misses _ _ _ (by decide),misses _ _ _ (by decide)⟩

end Concise.NativeJointConsistency
