import NativeSectionComplete

/-! Sections are determined by their values on the original ball centers.
The finite span detects pairings against its generators. The energy estimate
and density extend that conclusion to every class of Cauchy sequences. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeSectionCompleteness
open NativeHyperbolicSectionCarrier (Section BallPoint)
open NativeSectionCauchy
open NativeGaussianRational (norm)

/-- The fixed argument admits an eventual energy bound on a representative.
The same tolerance then controls every pair of varying classes. -/
theorem pairing_uniform_left (b : CompletedSection) (epsilon : Rat) (he : 0 < epsilon) :
    ∃ delta : Rat, 0 < delta ∧ ∀ x y, Close x y delta →
      NativeCauchyScalarCompleteness.Close (pairing x b) (pairing y b) epsilon := by
  obtain ⟨c,hc⟩ := Quotient.exists_rep b
  obtain ⟨B,hB,M,hM⟩ := cauchy_eventually_bounded c.cauchy
  refine ⟨epsilon/(B+1),tolerance_positive _ _ he (Rat.le_of_lt hB),?_⟩
  intro x y h
  obtain ⟨a,d,ha,hd,N,hN⟩ := h
  rw [← ha,← hd,← hc]
  refine ⟨pairingSequence a c,pairingSequence d c,rfl,rfl,N+M,fun n hn => ?_⟩
  change norm (NativeHyperbolicSectionPairing.pairing (a.values n) (c.values n) -
    NativeHyperbolicSectionPairing.pairing (d.values n) (c.values n)) < epsilon
  rw [← pairing_diff_left]
  have h0 := energy_nonneg (diff (a.values n) (d.values n))
  have h1 := pairing_energy_bound (diff (a.values n) (d.values n)) (c.values n)
  have h2 := Rat.mul_le_mul_of_nonneg_left (hM n (by omega)) h0
  have h3 := scaled_small _ _ _ h0 (Rat.le_of_lt hB) (hN n (by omega))
  grind

theorem pairing_uniform_right (a : CompletedSection) (epsilon : Rat) (he : 0 < epsilon) :
    ∃ delta : Rat, 0 < delta ∧ ∀ x y, Close x y delta →
      NativeCauchyScalarCompleteness.Close (pairing a x) (pairing a y) epsilon := by
  obtain ⟨c,hc⟩ := Quotient.exists_rep a
  obtain ⟨B,hB,M,hM⟩ := cauchy_eventually_bounded c.cauchy
  refine ⟨epsilon/(B+1),tolerance_positive _ _ he (Rat.le_of_lt hB),?_⟩
  intro x y h
  obtain ⟨b,d,hb,hd,N,hN⟩ := h
  rw [← hb,← hd,← hc]
  refine ⟨pairingSequence c b,pairingSequence c d,rfl,rfl,N+M,fun n hn => ?_⟩
  change norm (NativeHyperbolicSectionPairing.pairing (c.values n) (b.values n) -
    NativeHyperbolicSectionPairing.pairing (c.values n) (d.values n)) < epsilon
  rw [← pairing_diff_right]
  have h0 := energy_nonneg (diff (b.values n) (d.values n))
  have h1 := pairing_energy_bound (c.values n) (diff (b.values n) (d.values n))
  have h2 := Rat.mul_le_mul_of_nonneg_right (hM n (by omega)) h0
  have h3 := scaled_small _ _ _ h0 (Rat.le_of_lt hB) (hN n (by omega))
  grind

theorem pairing_converges_left {f : Nat → CompletedSection} {x : CompletedSection}
    (b : CompletedSection) (h : Converges f x) :
    NativeCauchyScalarCompleteness.Converges (fun n => pairing (f n) b) (pairing x b) := by
  intro epsilon he
  obtain ⟨delta,hd,hu⟩ := pairing_uniform_left b epsilon he
  obtain ⟨N,hN⟩ := h delta hd
  exact ⟨N,fun n hn => hu _ _ (hN n hn)⟩

theorem pairing_converges_right {f : Nat → CompletedSection} {x : CompletedSection}
    (a : CompletedSection) (h : Converges f x) :
    NativeCauchyScalarCompleteness.Converges (fun n => pairing a (f n)) (pairing a x) := by
  intro epsilon he
  obtain ⟨delta,hd,hu⟩ := pairing_uniform_right a epsilon he
  obtain ⟨N,hN⟩ := h delta hd
  exact ⟨N,fun n hn => hu _ _ (hN n hn)⟩

theorem evaluate_converges {f : Nat → CompletedSection} {x : CompletedSection}
    (z : BallPoint) (h : Converges f x) :
    NativeCauchyScalarCompleteness.Converges (fun n => evaluate (f n) z) (evaluate x z) := by
  simpa only [reproducing] using pairing_converges_right (coherent z) h

theorem pairing_embed_zero_of_evaluate_zero (x : CompletedSection)
    (hx : ∀ z, evaluate x z = NativeCauchyScalars.zero) (a : Section) :
    pairing (embed a) x = NativeCauchyScalars.zero := by
  refine Quotient.inductionOn a ?_
  intro rows
  change pairing (embed (NativeHyperbolicSectionCarrier.ofRows rows)) x = NativeCauchyScalars.zero
  induction rows with
  | nil => exact pairing_zero_left x
  | cons r rows ih =>
    rw [NativeHyperbolicSectionCarrier.ofRows_cons,embed_add,embed_scale,
      pairing_add_left,pairing_scale_left,ih]
    change NativeCauchyScalars.add (NativeCauchyScalars.mul _ (pairing (coherent r.2) x))
      NativeCauchyScalars.zero = NativeCauchyScalars.zero
    rw [reproducing,hx,NativeCauchyScalars.mul_zero,NativeCauchyScalars.add_zero]

/-- Orthogonality to the embedded finite span implies orthogonality to all classes. -/
theorem pairing_zero_of_embed_zero (x : CompletedSection)
    (hx : ∀ a, pairing (embed a) x = NativeCauchyScalars.zero) (y : CompletedSection) :
    pairing y x = NativeCauchyScalars.zero := by
  obtain ⟨a,ha⟩ := Quotient.exists_rep y
  rw [← ha]
  have h := pairing_converges_left x (representative_converges a)
  apply NativeCauchyScalarCompleteness.limit_unique h
  intro epsilon he
  refine ⟨0,fun n _ => ?_⟩
  change NativeCauchyScalarCompleteness.Close (pairing (embed (a.values n)) x) NativeCauchyScalars.zero epsilon
  rw [hx]
  exact NativeCauchyScalarCompleteness.close_refl _ _ he

theorem zero_of_evaluate_zero (x : CompletedSection)
    (hx : ∀ z, evaluate x z = NativeCauchyScalars.zero) : x=zero :=
  positive_definite x (pairing_zero_of_embed_zero x (pairing_embed_zero_of_evaluate_zero x hx) x)

theorem evaluate_injective (x y : CompletedSection) (h : evaluate x = evaluate y) : x=y := by
  have hz : add (neg x) y = zero := by
    apply zero_of_evaluate_zero
    intro z
    rw [evaluate_add,evaluate_neg_completed,congrFun h z,NativeCauchyScalars.neg_add]
  have hy := congrArg (add x) hz
  rw [← add_assoc,add_comm x (neg x),neg_add,zero_add,add_zero] at hy
  exact hy.symm

theorem ext_iff (x y : CompletedSection) : x=y ↔ ∀ z, evaluate x z = evaluate y z :=
  ⟨fun h _ => by rw [h],fun h => evaluate_injective x y (funext h)⟩

end Concise.NativeSectionCompleteness
