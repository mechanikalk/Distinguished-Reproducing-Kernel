import NativeBlindRecovery
import NativePointEmbedding

/-! Compare the incidence and area equations to the earlier simultaneous
equations on admitted inputs. The comparison retains the earlier archive.
Each signed step determines the same relation as the compact zero set. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram
open NativeJointSigned (Family Input selected successor canonical)
open NativeCompleteArchive (Registers prepare)
open NativeFourFamilySearch (Candidate Search)
open NativeRelationSelection (orthogonal zeroSet)
open NativeIncidenceClaims (fullBits)
open NativeSelection (point)
open NativeCompletedScalarAlgebra (Scalar)
universe u
variable {I : Type}

theorem compatible (f : Family I) : Equations f ↔ NativeSevenReadings.Equations f := by
  have he : NativeSevenReadings.Equations f ↔ NativeChartEquations.Equations f :=
    (NativeSevenReadings.equivalent f).trans ((NativeSelfSelection.equations_iff f).trans
      ((NativeRelationSelection.equations_iff f).trans
        ((NativeIncidence.equations_iff f).trans (NativeReturnObservations.equations_iff f))))
  rw [equations_iff,he]
  exact ⟨fun h => h.symm ▸ NativeChartEquations.satisfies I,NativeChartEquations.unique f⟩

theorem returns_zero (f : Family I) (hf : Equations f) : zeroSet f=orthogonal := by
  rw [(equations_iff f).mp hf]
  funext x y
  apply propext
  change canonical true (point x) (point y)=(0 : Scalar) ↔ _
  rw [canonical_eq]
  exact NativeReturnObservations.power_zero _ 2

theorem returns_step (f : Family I) (hf : Equations f) {sign : Bool} (s : Input sign I) :
    let k := encodeKernel s (f.1 sign)
    Step (zeroSet f) sign (encodeState s) k (encodeState (successor s)) ∧
    (Negative k ↔ sign=false) ∧ Incidence k=zeroSet f ∧
    (∀ b, Report (Incidence k) b ↔ ∀ i, b i=fullBits i) := by
  rw [returns_zero f hf,(equations_iff f).mp hf]
  intro k
  have l := identityRelabel (@orthogonal 2)
  have hs := embedded s
  obtain ⟨hn,hQ,_⟩ := blind l hs.1 (step_readout l hs)
  refine ⟨hs,hn,hQ,fun b => ?_⟩
  change Report (Incidence (encodeKernel s (canonical sign))) b ↔ _
  rw [hQ]
  exact (realization l).trans (and_iff_right rfl)

def Solution (f : Family (Registers I)) : Prop :=
  Equations f ∧ NativeSevenReadings.Solution.{u} f ∧
  ∀ sign (s : Input sign I) (t : Nat),
    let a := NativeJointSigned.orbit (prepare s) t
    let k := encodeKernel a (f.1 sign)
    (∀ c : Candidate, (Search.{u} Accepts c ↔ c=.complex 2) ∧
      (Search.{u} Completes c ↔ c=.complex 2)) ∧
    Step (zeroSet f) sign (encodeState a) k (encodeState (successor a)) ∧
    (Negative k ↔ sign=false) ∧ Incidence k=zeroSet f ∧
    (∀ b, Report (Incidence k) b ↔ ∀ i, b i=fullBits i)

theorem solution_iff (f : Family (Registers I)) : Solution.{u} f ↔ Equations f := by
  refine ⟨fun h => h.1,fun h => ?_⟩
  have old := (NativeSevenReadings.solution_iff.{u} f).mpr ((compatible f).mp h)
  exact ⟨h,old,fun sign s t =>
    ⟨selection.{u} _ (old.1.2.2 sign s t).1.samples,returns_step f h _⟩⟩

theorem unique_solution (I : Type) :
    ∃ f : Family (Registers I), Solution.{u} f ∧ ∀ g, Equations g → g=f := by
  obtain ⟨f,hf,hu⟩ := unique (Registers I)
  exact ⟨f,(solution_iff _).mpr hf,hu⟩

#print axioms compatible
#print axioms returns_step
#print axioms unique_solution
end Concise.NativeIncidenceDiagram
