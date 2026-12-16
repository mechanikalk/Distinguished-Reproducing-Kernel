import Concise.GenericTraceProjectors

/-! Exploratory pairing recovery. Existing complex vector-space structure is
retained. A Hermitian form is uniquely determined by its diagonal cubic kernel;
no positivity, nondegeneracy or independently supplied normalization is needed.
Transfer from the primitive datum to this precise kernel input is separate. -/
noncomputable section
namespace Concise.PairingRecovery
open ArbitraryHermitianGeometry

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem real_cube_injective {z w : ℂ}
    (hz : star z = z) (hw : star w = w) (h : z ^ 3 = w ^ 3) : z = w := by
  have hz' : (z.re : ℂ) = z := Complex.conj_eq_iff_re.mp hz
  have hw' : (w.re : ℂ) = w := Complex.conj_eq_iff_re.mp hw
  rw [← hz', ← hw'] at h ⊢
  congr 1
  apply (show Odd (3 : Nat) by decide).pow_injective
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_pow] using h)

/-- Complex polarization written as two elementary diagonal comparisons. -/
theorem form_eq_of_diagonal (B C : HermitianForm V)
    (h : ∀ x, B x x = C x x) : B = C := by
  ext x y
  have hsum := h (x + y)
  simp only [map_add, LinearMap.add_apply] at hsum
  have hmix := h (x + Complex.I • y)
  simp [map_add, map_smul] at hmix
  rw [h x, h y] at hsum hmix
  linear_combination (norm := ring_nf) (hsum + Complex.I * hmix) / 2
  simp [Complex.I_sq]

/-- Odd-degree diagonal kernel data fixes the complete Hermitian pairing. -/
theorem form_eq_of_diagonal_cubes (B C : HermitianForm V)
    (hB : ∀ x y, B y x = star (B x y))
    (hC : ∀ x y, C y x = star (C x y))
    (h : ∀ x, (B x x) ^ 3 = (C x x) ^ 3) : B = C := by
  apply form_eq_of_diagonal
  intro x
  exact real_cube_injective (hB x x).symm (hC x x).symm (h x)

theorem signed_form_unique (compact : Bool)
    (B : HermitianForm HermitianCycles.Homogeneous)
    (hB : ∀ x y, B y x = star (B x y))
    (h : ∀ x, (B x x) ^ 3 = (HermitianCycles.signedHermitian compact x x) ^ 3) :
    B = GenericTraceProjectors.signedForm compact := by
  apply form_eq_of_diagonal_cubes B _ hB (GenericTraceProjectors.signedForm_hermitian compact)
  simpa only [GenericTraceProjectors.signedForm_apply] using h

/-- Values on the affine chart determine the homogeneous sesquilinear form,
including vectors on the hyperplane at infinity. -/
theorem form_eq_of_affine_diagonal
    (B C : HermitianForm HermitianCycles.Homogeneous)
    (h : ∀ u : HermitianCycles.Affine,
      B (HermitianCycles.affineLift u) (HermitianCycles.affineLift u) =
      C (HermitianCycles.affineLift u) (HermitianCycles.affineLift u)) : B = C := by
  apply form_eq_of_diagonal
  intro x
  let a : HermitianCycles.Homogeneous := ![1, 0, 0]
  let v : HermitianCycles.Homogeneous := ![0, x 1, x 2]
  have ha : B a a = C a a := by simpa [a, HermitianCycles.affineLift] using h 0
  have hp : B (a + v) (a + v) = C (a + v) (a + v) := by
    have he : a + v = HermitianCycles.affineLift ![x 1, x 2] := by
      ext i; fin_cases i <;> simp [a, v, HermitianCycles.affineLift]
    simpa only [he] using h ![x 1, x 2]
  have hn : B (a - v) (a - v) = C (a - v) (a - v) := by
    have he : a - v = HermitianCycles.affineLift ![-x 1, -x 2] := by
      ext i; fin_cases i <;> simp [a, v, HermitianCycles.affineLift]
    simpa only [he] using h ![-x 1, -x 2]
  have hi : B (a + Complex.I • v) (a + Complex.I • v) =
      C (a + Complex.I • v) (a + Complex.I • v) := by
    have he : a + Complex.I • v =
        HermitianCycles.affineLift ![Complex.I * x 1, Complex.I * x 2] := by
      ext i; fin_cases i <;> simp [a, v, HermitianCycles.affineLift]
    simpa only [he] using h ![Complex.I * x 1, Complex.I * x 2]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at hp hn
  have hv : B v v = C v v := by linear_combination (hp + hn) / 2 - ha
  simp [map_add, map_smul] at hi
  rw [ha, hv] at hp hi
  have hav : B a v = C a v := by
    linear_combination (norm := ring_nf) (hp + Complex.I * hi) / 2
    simp [Complex.I_sq]
  have hva : B v a = C v a := by linear_combination hp - hav
  have hx : x = x 0 • a + v := by
    ext i; fin_cases i <;> simp [a, v]
  rw [hx]
  simp [map_add, map_smul, ha, hv, hav, hva]

/-- The actual compact affine cubic kernel determines the homogeneous pairing.
Hermitian symmetry removes cubic-root phases without an extra normalization. -/
theorem compact_kernel_pairing_unique
    (B : HermitianForm HermitianCycles.Homogeneous)
    (hB : ∀ x y, B y x = star (B x y))
    (h : ∀ u : HermitianCycles.Affine,
      (B (HermitianCycles.affineLift u) (HermitianCycles.affineLift u)) ^ 3 =
        Drk.FPL.KernelJetCarrier.kernel true 3 u u) :
    B = GenericTraceProjectors.signedForm true := by
  apply form_eq_of_affine_diagonal
  intro u
  apply real_cube_injective (hB _ _).symm
    (GenericTraceProjectors.signedForm_hermitian true _ _).symm
  rw [h, GenericTraceProjectors.signedForm_apply, HermitianCycles.affine_pairing]
  simp [Drk.FPL.KernelJetCarrier.kernel, HermitianCycles.signedDenominator]

theorem compact_kernel_pairing_exists_unique :
    ∃! B : HermitianForm HermitianCycles.Homogeneous,
      (∀ x y, B y x = star (B x y)) ∧
      ∀ u : HermitianCycles.Affine,
        (B (HermitianCycles.affineLift u) (HermitianCycles.affineLift u)) ^ 3 =
          Drk.FPL.KernelJetCarrier.kernel true 3 u u := by
  refine ⟨GenericTraceProjectors.signedForm true, ⟨?_, ?_⟩, ?_⟩
  · exact GenericTraceProjectors.signedForm_hermitian true
  · intro u
    rw [GenericTraceProjectors.signedForm_apply, HermitianCycles.affine_pairing]
    simp [Drk.FPL.KernelJetCarrier.kernel, HermitianCycles.signedDenominator]
  · intro B hB
    exact compact_kernel_pairing_unique B hB.1 hB.2

theorem compact_kernel_projection_exists_unique
    (B : HermitianForm HermitianCycles.Homogeneous)
    (hB : ∀ x y, B y x = star (B x y))
    (h : ∀ u : HermitianCycles.Affine,
      (B (HermitianCycles.affineLift u) (HermitianCycles.affineLift u)) ^ 3 =
        Drk.FPL.KernelJetCarrier.kernel true 3 u u)
    (x p : HermitianCycles.Homogeneous) (hp : B p p ≠ 0) :
    ∃! y : HermitianCycles.Homogeneous, B y p = 0 ∧ ∃ a : ℂ, x - y = a • p := by
  rw [compact_kernel_pairing_unique B hB h] at hp ⊢
  simp only [GenericTraceProjectors.signedForm_apply] at hp ⊢
  exact QuadranceSpread.projection_exists_unique true x p hp

/-- Kernel-compatible pairing gives exactly the existing retained/discarded
norm readouts. Their geometric normalization laws keep the non-null domains. -/
theorem compact_kernel_quadrance_spread
    (B : HermitianForm HermitianCycles.Homogeneous)
    (hB : ∀ x y, B y x = star (B x y))
    (h : ∀ u : HermitianCycles.Affine,
      (B (HermitianCycles.affineLift u) (HermitianCycles.affineLift u)) ^ 3 =
        Drk.FPL.KernelJetCarrier.kernel true 3 u u)
    (x p : HermitianCycles.Homogeneous) :
    B (x - GenericTraceProjectors.projector B p x)
        (x - GenericTraceProjectors.projector B p x) / B x x =
          QuadranceSpread.quadrance true x p ∧
    B (GenericTraceProjectors.projector B p x)
        (GenericTraceProjectors.projector B p x) / B x x =
          QuadranceSpread.pointLineSpread true x p := by
  rw [compact_kernel_pairing_unique B hB h]
  simp only [GenericTraceProjectors.projector_action, GenericTraceProjectors.signedForm_apply,
    QuadranceSpread.quadrance, QuadranceSpread.pointLineSpread,
    QuadranceSpread.projected, QuadranceSpread.discarded_eq, and_self]

end Concise.PairingRecovery
