import NativeIncidenceCalculus

/-! Concrete fixed assignments separating the three consistency checks.
Equality of updates is tested at every natural address. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace Concise.NativeIndependentChecks
open NativeGateUpdate (update)
open NativeIncidenceClaims (theory pattern fullBits)
open NativeJointConsistency (distinctDimensions upperAlternative specializes)

private def bits : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, i+1 => bits bs i

def withoutA := bits (pattern true false true)
def withoutB := bits (pattern true true false)
def withoutC := bits (pattern false true true)

def Fixed (b : Nat → Bool) : Prop := ∀ i, update theory [] b i=b i

/-- The rule heads and witness lists end before address 30. -/
theorem fixedA : Fixed withoutA := by
  intro i
  iterate 30
    cases i
    · rfl
    rename_i i
  rfl

theorem fixedB : Fixed withoutB := by
  intro i
  iterate 30
    cases i
    · rfl
    rename_i i
  rfl

theorem fixedC : Fixed withoutC := by
  intro i
  iterate 30
    cases i
    · rfl
    rename_i i
  rfl

theorem independent :
    (Fixed withoutA ∧ distinctDimensions withoutA=false ∧ upperAlternative withoutA=true ∧
      specializes withoutA=true ∧ withoutA 11≠fullBits 11) ∧
    (Fixed withoutB ∧ distinctDimensions withoutB=true ∧ upperAlternative withoutB=false ∧
      specializes withoutB=true ∧ withoutB 15≠fullBits 15) ∧
    (Fixed withoutC ∧ distinctDimensions withoutC=true ∧ upperAlternative withoutC=true ∧
      specializes withoutC=false ∧ withoutC 3≠fullBits 3) :=
  ⟨⟨fixedA,rfl,rfl,rfl,by decide⟩,⟨fixedB,rfl,rfl,rfl,by decide⟩,⟨fixedC,rfl,rfl,rfl,by decide⟩⟩

#print axioms update
#print axioms theory
#print axioms Fixed
#print axioms fullBits
#print axioms withoutA
#print axioms fixedA
#print axioms fixedB
#print axioms fixedC
#print axioms independent
end Concise.NativeIndependentChecks
