import Drk.Papers.DistinguishedReproducingKernel.KernelSectionExtension

/-!
An exact automorphism of the SAME complex scalar RKHS kernel has a canonical
complex-unitary lift on the entire RKHS. Label bijectivity supplies coverage;
the existing Gram extension supplies bounded complex linearity and unitarity.
Agreement on all evaluation sections supplies uniqueness, composition and
inverse laws, so exact relations between label automorphisms lift as well.

This constructs the Hilbert-space operator without a finite-dimensional chart.
It does not identify its action with a specified whole-state successor, prove
that an arbitrary candidate preserves this kernel, or define a determinant on
an infinite-dimensional RKHS. A finite decoded phase still needs its own
transport identification. Weighted/projective and conjugated kernel actions
are not identified with the exact unweighted symmetries treated here.
-/

noncomputable section
namespace Drk.DRK.KernelAutomorphismLift

open KernelSectionExtension

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

/-- The canonical lift of a bijective exact symmetry of the maintained
complex scalar kernel. No Hilbert-space operator is supplied. -/
-- Review role: SUPPORT | KernelAutomorphismLift.lift
def lift (e : X ≃ X)
    (hK : ∀ z w, RKHS.kernel H (e z) (e w) 1 = RKHS.kernel H z w 1) :
    H ≃ₗᵢ[ℂ] H :=
  weightedUnitary e (fun _ => 1) e.surjective (by simp) (by simpa using hK)

/-- Every evaluation section is carried along the given label automorphism. -/
-- Review role: MAIN | KernelAutomorphismLift.lift_section
theorem lift_section (e : X ≃ X)
    (hK : ∀ z w, RKHS.kernel H (e z) (e w) 1 = RKHS.kernel H z w 1) (x : X) :
    lift e hK (RKHS.kerFun H x 1) = RKHS.kerFun H (e x) 1 := by
  simpa [lift] using weightedUnitary_section e (fun _ => 1) e.surjective
    (by simp) (by simpa using hK) x

/-- Every finite expansion retains its original complex coefficients. The
same constructed lift acts on the complete expression, not an unrelated map
specified only on individual generators. -/
-- Review role: MAIN | KernelAutomorphismLift.lift_finite_expansion
theorem lift_finite_expansion (e : X ≃ X)
    (hK : ∀ z w, RKHS.kernel H (e z) (e w) 1 = RKHS.kernel H z w 1)
    (c : X →₀ ℂ) :
    lift e hK (Finsupp.linearCombination ℂ (fun x => RKHS.kerFun H x 1) c) =
      Finsupp.linearCombination ℂ (fun x => RKHS.kerFun H (e x) 1) c := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    lift_section]

/-- The lift acts on arbitrary RKHS content as inverse pullback, not only
on the dense family of evaluation sections. -/
-- Review role: BRIDGE | KernelAutomorphismLift.lift_evaluation
theorem lift_evaluation (e : X ≃ X)
    (hK : ∀ z w, RKHS.kernel H (e z) (e w) 1 = RKHS.kernel H z w 1)
    (a : H) (x : X) : (lift e hK a) x = a (e.symm x) := by
  simpa [lift] using weightedUnitary_apply e (fun _ => 1)
    (by simp) (by simpa using hK) a x

/-- All-section agreement determines the same full unitary by dense-span
uniqueness. No finite set of carried labels is asserted to be determining. -/
-- Review role: MAIN | KernelAutomorphismLift.lift_unique
theorem lift_unique (e : X ≃ X)
    (hK : ∀ z w, RKHS.kernel H (e z) (e w) 1 = RKHS.kernel H z w 1)
    (T : H ≃ₗᵢ[ℂ] H)
    (hT : ∀ x, T (RKHS.kerFun H x 1) = RKHS.kerFun H (e x) 1) :
    lift e hK = T := by
  have hcov : ∀ z w, (1 : ℂ) * star (1 : ℂ) *
      RKHS.kernel H (e z) (e w) 1 = RKHS.kernel H z w 1 := by
    simpa using hK
  have he := operator_unique (weightedImages (H := H) e (fun _ => 1))
    (weightedImages_gram e (fun _ => 1) hcov)
    T.toLinearIsometry.toContinuousLinearMap (by
      intro x
      simpa [weightedImages] using hT x)
  apply LinearIsometryEquiv.ext
  intro a
  change operator (weightedImages (H := H) e (fun _ => 1)) a = T a
  exact congrArg (fun S : H →L[ℂ] H => S a) he

/-- The identity label transport lifts to the identity on the full RKHS. -/
-- Review role: BRIDGE | KernelAutomorphismLift.lift_identity
theorem lift_identity :
    lift (H := H) (Equiv.refl X) (fun _ _ => rfl) = LinearIsometryEquiv.refl ℂ H := by
  exact lift_unique _ _ _ (fun _ => rfl)

/-- Label composition and operator composition have the same order: f acts
first, then e. The composite kernel identity is calculated from the inputs. -/
-- Review role: MAIN | KernelAutomorphismLift.lift_composition
theorem lift_composition (e f : X ≃ X)
    (he : ∀ z w, RKHS.kernel H (e z) (e w) 1 = RKHS.kernel H z w 1)
    (hf : ∀ z w, RKHS.kernel H (f z) (f w) 1 = RKHS.kernel H z w 1) :
    lift (f.trans e) (fun z w => (he (f z) (f w)).trans (hf z w)) =
      (lift f hf).trans (lift e he) := by
  apply lift_unique
  intro x
  change lift e he (lift f hf (RKHS.kerFun H x 1)) = _
  rw [lift_section, lift_section]
  rfl

/-- Inverting the constructed operator inverts its prescribed label action. -/
-- Review role: BRIDGE | KernelAutomorphismLift.lift_inverse_section
theorem lift_inverse_section (e : X ≃ X)
    (he : ∀ z w, RKHS.kernel H (e z) (e w) 1 = RKHS.kernel H z w 1) (x : X) :
    (lift e he).symm (RKHS.kerFun H x 1) = RKHS.kerFun H (e.symm x) 1 := by
  apply (lift e he).injective
  rw [LinearIsometryEquiv.apply_symm_apply, lift_section, e.apply_symm_apply]

/-- Kernel invariance of the inverse is derived, and its canonical lift is
the inverse of the original lift. -/
-- Review role: MAIN | KernelAutomorphismLift.lift_inverse
theorem lift_inverse (e : X ≃ X)
    (he : ∀ z w, RKHS.kernel H (e z) (e w) 1 = RKHS.kernel H z w 1) :
    lift e.symm (fun z w => by simpa using (he (e.symm z) (e.symm w)).symm) =
      (lift e he).symm := by
  exact lift_unique _ _ _ (lift_inverse_section e he)

/-- A candidate label conjugation relation transfers to the constructed
operators themselves. This includes the quaternionic inversion relation,
without postulating any relation between independently chosen lifts. -/
-- Review role: MAIN | KernelAutomorphismLift.lift_inversion_relation
theorem lift_inversion_relation (e f : X ≃ X)
    (he : ∀ z w, RKHS.kernel H (e z) (e w) 1 = RKHS.kernel H z w 1)
    (hf : ∀ z w, RKHS.kernel H (f z) (f w) 1 = RKHS.kernel H z w 1)
    (hrel : ∀ x, e (f (e.symm x)) = f.symm x) :
    (lift e he).symm.trans ((lift f hf).trans (lift e he)) = (lift f hf).symm := by
  have hfinv : ∀ z w, RKHS.kernel H (f.symm z) (f.symm w) 1 =
      RKHS.kernel H z w 1 := by
    intro z w
    simpa using (hf (f.symm z) (f.symm w)).symm
  calc
    _ = lift f.symm hfinv := (lift_unique f.symm hfinv _ (by
      intro x
      change lift e he (lift f hf ((lift e he).symm (RKHS.kerFun H x 1))) = _
      rw [lift_inverse_section, lift_section, lift_section, hrel])).symm
    _ = _ := lift_inverse f hf

end Drk.DRK.KernelAutomorphismLift
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
