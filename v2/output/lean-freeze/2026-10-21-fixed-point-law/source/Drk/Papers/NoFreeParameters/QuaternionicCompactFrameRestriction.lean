import Drk.Papers.NoFreeParameters.QuaternionicCompactNormCubic

/-!
All-sample two-frame reduction for the SPECIFIED quaternionic norm-cubic
homogeneous kernel. Four probe frames supported on two distinct coordinates
see only those coordinates of each ambient sample. That projected pair is
an affine frame times a left quaternionic factor, or the infinity frame;
its zero case contributes weight zero. The two factors in the actual
reproducing product cancel to the nonnegative real weight normSq(s)^3.

The sampling space and measure are unchanged. In particular this is not a
restriction of a reproducing measure to a projective line. Arbitrarily many
ambient homogeneous coordinates are permitted. The calculation excludes this
specific full-valued kernel and does not identify every HP^m candidate with it.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicCompactFrameRestriction
open Quaternion MeasureTheory
open QuaternionicCompactNormCubic (Label frame framePair frameKernel kernel probe product)

-- Review role: SUPPORT | QuaternionicCompactFrameRestriction.pairLabel
def pairLabel (u : Fin 2 → ℍ) : Label := by
  classical
  exact if u 0 = 0 then none else some ((u 0)⁻¹ * u 1)

-- Review role: SUPPORT | QuaternionicCompactFrameRestriction.pairScale
def pairScale (u : Fin 2 → ℍ) : ℍ := by
  classical
  exact if u 0 = 0 then u 1 else u 0

/-- Includes infinity and the zero pair without discarding any sample. -/
-- Review role: MAIN | QuaternionicCompactFrameRestriction.pair_factorization
theorem pair_factorization (u : Fin 2 → ℍ) :
    u = fun i => pairScale u * frame (pairLabel u) i := by
  by_cases h : u 0 = 0
  · funext i
    fin_cases i <;> simp [pairScale, pairLabel, h, frame]
  · funext i
    fin_cases i
    · simp [pairScale, pairLabel, h, frame]
    · simp only [pairScale, pairLabel, h, if_false, frame]
      change u 1 = u 0 * ((u 0)⁻¹ * u 1)
      rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

private def cubic (q : ℍ) : ℍ := normSq q • q

private theorem cubic_mul (q r : ℍ) : cubic (q*r) = cubic q * cubic r := by
  simp only [cubic, map_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm (normSq q) (normSq r)]

private theorem cubic_star (q : ℍ) : cubic (star q) = star (cubic q) := by
  simp [cubic, Quaternion.star_smul, normSq_star]

private theorem cubic_norm (q : ℍ) : normSq (cubic q) = normSq q ^ 3 := by
  simp only [cubic, Quaternion.normSq_smul]
  ring

private theorem frameKernel_right (u v : Fin 2 → ℍ) (s : ℍ) :
    frameKernel u (fun i => s * v i) = frameKernel u v * star (cubic s) := by
  have hp : framePair u (fun i => s * v i) = framePair u v * star s := by
    simp only [framePair, Fin.sum_univ_two, star_mul, add_mul, mul_assoc]
  change cubic (framePair u (fun i => s * v i)) = cubic (framePair u v) * star (cubic s)
  rw [hp, cubic_mul, cubic_star]

private theorem frameKernel_left (u v : Fin 2 → ℍ) (s : ℍ) :
    frameKernel (fun i => s * u i) v = cubic s * frameKernel u v := by
  have hp : framePair (fun i => s * u i) v = s * framePair u v := by
    simp only [framePair, Fin.sum_univ_two, mul_add, mul_assoc]
  change cubic (framePair (fun i => s * u i) v) = cubic s * cubic (framePair u v)
  rw [hp, cubic_mul]

/-- Cancellation is on the complete quaternionic product, before real readout. -/
-- Review role: MAIN | QuaternionicCompactFrameRestriction.frame_product_reduction
theorem frame_product_reduction (p q : Label) (u : Fin 2 → ℍ) :
    frameKernel (frame p) u * frameKernel u (frame q) =
      normSq (pairScale u)^3 • (kernel p (pairLabel u) * kernel (pairLabel u) q) := by
  conv_lhs => rw [pair_factorization u]
  rw [frameKernel_right, frameKernel_left]
  change (kernel p (pairLabel u) * star (cubic (pairScale u))) *
      (cubic (pairScale u) * kernel (pairLabel u) q) = _
  rw [mul_assoc, ← mul_assoc (star _) (cubic _) _, star_mul_self, cubic_norm,
    Quaternion.coe_mul_eq_smul, mul_smul_comm]

/-- The existing four-probe obstruction now admits every raw two-frame as a
sampling label, including zero projections and the infinity chart. -/
-- Review role: MAIN | QuaternionicCompactFrameRestriction.no_two_frame_reproduction
theorem no_two_frame_reproduction {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (sample : X → Fin 2 → ℍ)
    (hInt : ∀ a b : Fin 4, Integrable (fun x =>
      frameKernel (frame (probe a)) (sample x) *
        frameKernel (sample x) (frame (probe b))) μ)
    (hrep : ∀ a b : Fin 4, (∫ x,
      frameKernel (frame (probe a)) (sample x) *
        frameKernel (sample x) (frame (probe b)) ∂μ) = kernel (probe a) (probe b)) : False := by
  apply QuaternionicCompactNormCubic.no_weighted_reproduction μ
    (fun x => pairLabel (sample x)) (fun x => normSq (pairScale (sample x))^3)
    (fun _ => pow_nonneg Quaternion.normSq_nonneg _)
  · intro a b
    simpa only [frame_product_reduction, product] using hInt a b
  · intro a b
    simpa only [frame_product_reduction, product] using hrep a b

section Ambient
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Review role: SUPPORT | QuaternionicCompactFrameRestriction.ambientPair
def ambientPair (u v : ι → ℍ) : ℍ := ∑ i, u i * star (v i)

-- Review role: SUPPORT | QuaternionicCompactFrameRestriction.ambientKernel
def ambientKernel (u v : ι → ℍ) : ℍ := normSq (ambientPair u v) • ambientPair u v

-- Review role: SUPPORT | QuaternionicCompactFrameRestriction.insertFrame
def insertFrame (i j : ι) (u : Fin 2 → ℍ) : ι → ℍ :=
  Pi.single i (u 0) + Pi.single j (u 1)

-- Review role: SUPPORT | QuaternionicCompactFrameRestriction.projectFrame
def projectFrame (i j : ι) (u : ι → ℍ) : Fin 2 → ℍ := ![u i, u j]

private theorem pair_insert_left (i j : ι) (u : Fin 2 → ℍ) (v : ι → ℍ) :
    ambientPair (insertFrame i j u) v = framePair u (projectFrame i j v) := by
  simp [ambientPair, insertFrame, projectFrame, framePair, Fin.sum_univ_two,
    add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul]

private theorem pair_insert_right (i j : ι) (u : ι → ℍ) (v : Fin 2 → ℍ) :
    ambientPair u (insertFrame i j v) = framePair (projectFrame i j u) v := by
  have hs (k : ι) (a : ℍ) (x : ι) :
      star ((Pi.single k a : ι → ℍ) x) = (Pi.single k (star a) : ι → ℍ) x := by
    by_cases h : x = k <;> simp [Pi.single_apply, h]
  simp only [ambientPair, insertFrame, Pi.add_apply, star_add, mul_add,
    Finset.sum_add_distrib, hs]
  simp [projectFrame, framePair, Fin.sum_univ_two, Pi.single_apply, mul_ite]

/-- Actual ambient contractions against a supported probe retain precisely
its two sample coordinates; no assumption restricts other sample coordinates. -/
-- Review role: MAIN | QuaternionicCompactFrameRestriction.kernel_frame_restriction
theorem kernel_frame_restriction (i j : ι) (u : Fin 2 → ℍ) (v : ι → ℍ) :
    ambientKernel (insertFrame i j u) v = frameKernel u (projectFrame i j v) ∧
      ambientKernel v (insertFrame i j u) = frameKernel (projectFrame i j v) u := by
  constructor
  · simp only [ambientKernel, pair_insert_left, frameKernel]
  · simp only [ambientKernel, pair_insert_right, frameKernel]

/-- Distinct coordinate slots preserve the actual probe-probe return values. -/
-- Review role: MAIN | QuaternionicCompactFrameRestriction.inserted_kernel
theorem inserted_kernel (i j : ι) (hij : i ≠ j) (u v : Fin 2 → ℍ) :
    ambientKernel (insertFrame i j u) (insertFrame i j v) = frameKernel u v := by
  rw [(kernel_frame_restriction i j u _).1]
  have h : projectFrame i j (insertFrame i j v) = v := by
    funext a
    fin_cases a <;> simp [projectFrame, insertFrame, hij, hij.symm]
  rw [h]

/-- The ambient sample reduces to one nonnegative weight under the SAME
measure, even when its selected two-coordinate projection vanishes. -/
-- Review role: MAIN | QuaternionicCompactFrameRestriction.ambient_product_reduction
theorem ambient_product_reduction (i j : ι) (p q : Label) (x : ι → ℍ) :
    ambientKernel (insertFrame i j (frame p)) x *
      ambientKernel x (insertFrame i j (frame q)) =
      normSq (pairScale (projectFrame i j x))^3 •
        (kernel p (pairLabel (projectFrame i j x)) *
          kernel (pairLabel (projectFrame i j x)) q) := by
  rw [(kernel_frame_restriction i j (frame p) x).1,
    (kernel_frame_restriction i j (frame q) x).2, frame_product_reduction]

/-- Any finite homogeneous ambient row with two distinct coordinates has
this specified-kernel obstruction. All ambient samples and the original
positive scalar measure are retained, rather than restricted to the probe line. -/
-- Review role: MAIN | QuaternionicCompactFrameRestriction.no_ambient_reproduction
theorem no_ambient_reproduction {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (sample : X → ι → ℍ) (i j : ι) (hij : i ≠ j)
    (hInt : ∀ a b : Fin 4, Integrable (fun x =>
      ambientKernel (insertFrame i j (frame (probe a))) (sample x) *
        ambientKernel (sample x) (insertFrame i j (frame (probe b)))) μ)
    (hrep : ∀ a b : Fin 4, (∫ x,
      ambientKernel (insertFrame i j (frame (probe a))) (sample x) *
        ambientKernel (sample x) (insertFrame i j (frame (probe b))) ∂μ) =
      ambientKernel (insertFrame i j (frame (probe a)))
        (insertFrame i j (frame (probe b)))) : False := by
  apply no_two_frame_reproduction μ (fun x => projectFrame i j (sample x))
  · intro a b
    simpa only [(kernel_frame_restriction i j (frame (probe a)) _).1,
      (kernel_frame_restriction i j (frame (probe b)) _).2] using hInt a b
  · intro a b
    have h := hrep a b
    rw [inserted_kernel i j hij] at h
    simpa only [(kernel_frame_restriction i j (frame (probe a)) _).1,
      (kernel_frame_restriction i j (frame (probe b)) _).2, kernel] using h


-- Review role: SUPPORT | QuaternionicCompactFrameRestriction.gaugedKernel
def gaugedKernel (g : (ι → ℍ) → ℝ) (u v : ι → ℍ) : ℍ :=
  (g u * g v) • ambientKernel u v

/-- Real frame normalization, including unit frames, changes only the
nonnegative sampling weight. Its endpoint factors cancel using the SAME μ. -/
-- Review role: MAIN | QuaternionicCompactFrameRestriction.no_gauged_ambient_reproduction
theorem no_gauged_ambient_reproduction {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (sample : X → ι → ℍ) (i j : ι) (hij : i ≠ j)
    (g : (ι → ℍ) → ℝ)
    (hg : ∀ a : Fin 4, g (insertFrame i j (frame (probe a))) ≠ 0)
    (hInt : ∀ a b : Fin 4, Integrable (fun x =>
      gaugedKernel g (insertFrame i j (frame (probe a))) (sample x) *
        gaugedKernel g (sample x) (insertFrame i j (frame (probe b)))) μ)
    (hrep : ∀ a b : Fin 4, (∫ x,
      gaugedKernel g (insertFrame i j (frame (probe a))) (sample x) *
        gaugedKernel g (sample x) (insertFrame i j (frame (probe b))) ∂μ) =
      gaugedKernel g (insertFrame i j (frame (probe a)))
        (insertFrame i j (frame (probe b)))) : False := by
  let label := fun x => pairLabel (projectFrame i j (sample x))
  let w := fun x => (g (sample x))^2 * normSq (pairScale (projectFrame i j (sample x)))^3
  have hp (a b : Fin 4) (x : X) :
      gaugedKernel g (insertFrame i j (frame (probe a))) (sample x) *
        gaugedKernel g (sample x) (insertFrame i j (frame (probe b))) =
      (g (insertFrame i j (frame (probe a))) * g (insertFrame i j (frame (probe b)))) •
        (w x • product a b (label x)) := by
    simp only [gaugedKernel, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [ambient_product_reduction, smul_smul]
    dsimp only [w, label, product]
    congr 1
    ring
  have heq (a b : Fin 4) : (fun x => w x • product a b (label x)) = fun x =>
      (g (insertFrame i j (frame (probe a))) * g (insertFrame i j (frame (probe b))))⁻¹ •
        (gaugedKernel g (insertFrame i j (frame (probe a))) (sample x) *
          gaugedKernel g (sample x) (insertFrame i j (frame (probe b)))) := by
    funext x
    rw [hp, smul_smul, inv_mul_cancel₀ (mul_ne_zero (hg a) (hg b)), one_smul]
  apply QuaternionicCompactNormCubic.no_weighted_reproduction μ label w
    (fun x => mul_nonneg (sq_nonneg _) (pow_nonneg Quaternion.normSq_nonneg _))
  · intro a b
    rw [heq]
    exact (hInt a b).smul (_ : ℝ)
  · intro a b
    rw [heq, integral_smul, hrep, gaugedKernel, inserted_kernel i j hij,
      smul_smul, inv_mul_cancel₀ (mul_ne_zero (hg a) (hg b)), one_smul]
    rfl

end Ambient
end Drk.FPL.QuaternionicCompactFrameRestriction
