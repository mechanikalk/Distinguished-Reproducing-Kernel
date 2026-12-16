import NativeArchiveSearch
import NativeNumeralGraph

/-! Replace the list of input tests with a condition on all interpreted
claims. The decoded overlap is an output. The given signed evaluation
rules are still applied to this overlap. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace Concise.NativeSelfSelection
open NativeSelection (Vec vector)
open NativeRelationSelection (Stable Relation Decodes zeroSet)
open NativeJointSigned (Family Input direction partner content)
open NativeAdmittedInputs (Rows input)
open NativeReturnObservations (transition)
open NativeChartEquations (answers calculated)
open NativeIncidenceClaims (holds theory fullBits)
open NativeClaimRecovery (Recoverable geometric_iff)
open NativeGeometricClaims (Feedback Reports display feedback_solution)
open NativeIncidencePlane (actualChart actual_E actual_F)
open NativeCompletedScalarAlgebra (Scalar)
variable {I : Type} {sign : Bool}

def Equations (f : Family I) : Prop :=
  ∀ m (u v : Vec m) (P : Relation m) (h : Recoverable theory (holds u v P)),
    ∃ g : Vec m → Vec m → Scalar, ∃ hg : Decodes P g,
      ∀ face (r : Rows I),
        let hfix := NativeRelationSelection.fixed ((geometric_iff _ _ _).mp h) hg
        let w := transition ((NativeIncidence.fixed_iff _ _ _).mp hfix)
        answers f (input w face r)=calculated w face r

theorem equations_iff (f : Family I) : Equations f ↔ NativeRelationSelection.Equations f := by
  constructor
  · intro h m u v P hs g hg
    obtain ⟨k,hk,hh⟩ := h m u v P ((geometric_iff _ _ _).mpr hs)
    have he : g=k := ((NativeRelationSelection.decodes hs g).mp hg).trans
      ((NativeRelationSelection.decodes hs k).mp hk).symm
    subst g
    exact hh
  · intro h m u v P hr
    have hs := (geometric_iff _ _ _).mp hr
    have hd := (NativeRelationSelection.decodes hs _).mpr rfl
    exact ⟨_,hd,h m u v P hs _ hd⟩

def Realizes (f : Family I) (s : Input sign I) (q : Nat → Vec 2) : Prop :=
  Feedback (zeroSet f) (vector (direction s)) (vector (partner s)) q ∧
    Reports (vector (direction s)) q (vector (direction s)) (vector (partner s)) (zeroSet f)

theorem realization (f : Family I) (hf : Equations f) (s : Input sign I) (q : Nat → Vec 2) :
    Realizes f s q ↔ q=display (actualChart f ((equations_iff f).mp hf) s) fullBits := by
  have h := (equations_iff _).mp hf
  have hs := (NativeRelationSelection.reproduced f h s).1
  unfold Realizes
  rw [← actual_E f h s,← actual_F f h s]
  have he := feedback_solution (actualChart f h s) q (vector (direction s))
    (vector (partner s)) (zeroSet f)
  rw [and_iff_right hs] at he
  rw [actual_E,actual_F] at he ⊢
  exact he

theorem returns (f : Family I) (hf : Equations f) (s : Input sign I) :
    Recoverable theory (holds (vector (direction s)) (vector (partner s)) (zeroSet f)) ∧
    ∃ q, Realizes f s q ∧ ∀ r, Realizes f s r → r=q := by
  have hr := (NativeRelationSelection.reproduced f ((equations_iff _).mp hf) s).1
  exact ⟨(geometric_iff _ _ _).mpr hr,_,(realization _ hf s _).mpr rfl,
    fun r => (realization _ hf s r).mp⟩

theorem unique (I : Type) :
    ∃ f : Family I, Equations f ∧ ∀ g, Equations g → g=f := by
  have he (g : Family I) : Equations g ↔ NativeChartEquations.Equations g :=
    (equations_iff g).trans ((NativeRelationSelection.equations_iff g).trans
      ((NativeIncidence.equations_iff g).trans (NativeReturnObservations.equations_iff g)))
  exact ⟨NativeJointSigned.selected I,(he _).mpr (NativeChartEquations.satisfies I),
    fun g h => NativeChartEquations.unique g ((he _).mp h)⟩

end Concise.NativeSelfSelection
