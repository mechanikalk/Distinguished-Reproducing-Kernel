import NativeConstructiveBridge

/-! Apply the seven readings to the equations on both signs. Each
prepared step recovers a report for its own compact zero relation. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeSevenReadings
open NativeSelection (Vec vector)
open NativeJointSigned (Family Input direction partner orbit)
open NativeAdmittedInputs (Rows input)
open NativeChartEquations (answers calculated)
open NativeCompleteArchive (Registers prepare)
open NativeRelationSelection (Relation Decodes zeroSet)
open NativeIncidenceClaims (fullBits)
open NativeConstructiveBridge (Seven Accepts stable five_iff seven_iff)
open NativeDirectUpdate (Fixed)
open NativeFourFamilySearch (Candidate Search)
open NativeCompletedScalarAlgebra (Scalar)
universe u
variable {I : Type}

def Equations (f : Family I) : Prop :=
  ∀ m (u v : Vec m) (P : Relation m) (b : Nat → Bool) (hf : Fixed b) (hr : Seven b u v P),
    ∃ g : Vec m → Vec m → Scalar, ∃ hg : Decodes P g,
      ∀ face (r : Rows I),
        let hfix := NativeRelationSelection.fixed (stable hf hr) hg
        let w := NativeReturnObservations.transition ((NativeIncidence.fixed_iff _ _ _).mp hfix)
        answers f (input w face r)=calculated w face r

theorem equivalent (f : Family I) : Equations f ↔ NativeSelfSelection.Equations f := by
  constructor
  · intro h m u v P hr
    have hf := NativeConstructiveSelection.exists_full.1
    have hs := (NativeClaimRecovery.geometric_iff _ _ _).mp hr
    exact h m u v P fullBits hf ((seven_iff hf).mpr (NativeGeometricClaims.full_represents hs))
  · intro h m u v P b hf hr
    exact h m u v P ((NativeClaimRecovery.geometric_iff _ _ _).mpr (stable hf hr))

def Reports (f : Family I) {sign : Bool} (a : Input sign I) (b : Nat → Bool) :=
  Fixed b ∧ Seven b (vector (direction a)) (vector (partner a)) (zeroSet f)

theorem returned (f : Family I) (hf : Equations f) {sign : Bool} (a : Input sign I) :
    Reports f a fullBits ∧ ∀ b, Reports f a b → ∀ i, b i=fullBits i := by
  have h := (NativeSelfSelection.returns f ((equivalent f).mp hf) a).1
  have hs := (NativeClaimRecovery.geometric_iff _ _ _).mp h
  have he := NativeConstructiveSelection.exists_full.1
  exact ⟨⟨he,(seven_iff he).mpr (NativeGeometricClaims.full_represents hs)⟩,
    fun _ hr => (five_iff.mp ⟨hr.1,hr.2.1⟩).1⟩

def Solution (f : Family (Registers I)) : Prop :=
  NativeIncidenceCalculus.Solution.{u} f ∧ Equations f ∧
  ∀ sign (s : Input sign I) (t : Nat),
    let a := orbit (prepare s) t
    (Reports f a fullBits ∧ ∀ b, Reports f a b → ∀ i, b i=fullBits i) ∧
    ∀ c : Candidate, Search.{u} Accepts c ↔ c=.complex 2

theorem solution_iff (f : Family (Registers I)) : Solution.{u} f ↔ Equations f := by
  refine ⟨fun h => h.2.1,fun h => ?_⟩
  have hs := (NativeIncidenceCalculus.solution_iff.{u} f).mpr ((equivalent _).mp h)
  exact ⟨hs,h,fun sign s t => ⟨returned _ h _,NativeConstructiveBridge.selection.{u} _
    (hs.2.2 sign s t).1.samples⟩⟩

theorem unique_solution (I : Type) :
    ∃ f : Family (Registers I), Solution.{u} f ∧ ∀ g, Equations g → g=f := by
  obtain ⟨f,hf,hu⟩ := NativeIncidenceCalculus.unique_solution.{u} I
  exact ⟨f,(solution_iff _).mpr ((equivalent _).mpr hf.1),fun g h => hu g ((equivalent _).mp h)⟩

#print axioms unique_solution
end Concise.NativeSevenReadings
