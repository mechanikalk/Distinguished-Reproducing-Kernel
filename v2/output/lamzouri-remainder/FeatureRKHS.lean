import Mathlib.Analysis.InnerProductSpace.Reproducing

/-!
A Hilbert feature family produces an RKHS on its original labels.
The Hilbert space is the closed feature span with its inherited norm; no
new measure, normalization, totality assumption or physical realization is added.
This exploration is outside the active Drk import closure.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.Exploration.FeatureRKHS

open scoped InnerProductSpace

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev core (φ : X → H) : Submodule ℂ H :=
  (Submodule.span ℂ (Set.range φ)).topologicalClosure

def feature (φ : X → H) (x : X) : core φ :=
  ⟨φ x, Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self x))⟩

def evaluate (φ : X → H) : core φ →L[ℂ] (X → ℂ) :=
  ContinuousLinearMap.pi fun x => (innerSL ℂ (φ x)).comp (core φ).subtypeL

theorem evaluate_injective (φ : X → H) : Function.Injective (evaluate φ) := by
  intro f g hfg
  apply Subtype.ext
  apply sub_eq_zero.mp
  have hz (x : X) : inner ℂ (φ x) ((f : H) - (g : H)) = 0 := by
    rw [inner_sub_right, sub_eq_zero]
    exact congrFun hfg x
  have hp : (f : H) - (g : H) ∈ (Submodule.span ℂ (Set.range φ))ᗮ := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, rfl⟩ := hw
      exact hz x
    | zero => simp
    | add w v hw hv ihw ihv => simp [inner_add_left, ihw, ihv]
    | smul a w hw ih => simp [inner_smul_left, ih]
  have hc : (f : H) - (g : H) ∈ (core φ)ᗮ := by
    simpa [core] using hp
  exact inner_self_eq_zero.mp
    (Submodule.inner_right_of_mem_orthogonal ((core φ).sub_mem f.property g.property) hc)

instance (φ : X → H) : RKHS ℂ (core φ) X ℂ where
  coeCLM := evaluate φ
  coeCLM_injective := evaluate_injective φ

theorem evaluation_bound (φ : X → H) (f : core φ) (x : X) :
    ‖evaluate φ f x‖ ≤ ‖φ x‖ * ‖f‖ := norm_inner_le_norm _ _

instance coreComplete [CompleteSpace H] (φ : X → H) : CompleteSpace (core φ) :=
  Submodule.topologicalClosure.completeSpace (Submodule.span ℂ (Set.range φ))

/-- The reproducing section is exactly the original Hilbert feature. -/
theorem kerFun_one [CompleteSpace H] (φ : X → H) (x : X) :
    RKHS.kerFun (core φ) x 1 = feature φ x := by
  apply ext_inner_right ℂ
  intro f
  rw [RKHS.kerFun_inner]
  change inner ℂ (1 : ℂ) (inner ℂ (φ x) (f : H)) = inner ℂ (φ x) (f : H)
  simp

/-- The SAME Hilbert Gram kernel, with no rescaling. -/
theorem kernel_eq_gram [CompleteSpace H] (φ : X → H) (x y : X) :
    RKHS.kernel (core φ) x y 1 = inner ℂ (φ x) (φ y) := by
  rw [← RKHS.kerFun_apply, kerFun_one]
  rfl

/-- Its canonical inclusion realizes all sections in the original Hilbert space. -/
theorem inclusion_kerFun [CompleteSpace H] (φ : X → H) (x : X) :
    (core φ).subtypeₗᵢ (RKHS.kerFun (core φ) x 1) = φ x := by
  rw [kerFun_one]
  rfl

#print axioms evaluate_injective
#print axioms kerFun_one
#print axioms kernel_eq_gram
#print axioms inclusion_kerFun

end Drk.Exploration.FeatureRKHS
