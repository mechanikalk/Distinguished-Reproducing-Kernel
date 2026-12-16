import NativeSectionCauchyPositive

/-! Scalar multiplication by the actual constructed Cauchy scalar classes.
The variable-coefficient action is proved Cauchy and representative-independent
from the finite section energy estimates, not assumed continuous. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeSectionCauchy
open NativeGaussianRational (Scalar norm norm_nonneg)
open NativeHyperbolicSectionCarrier (Section BallPoint)

theorem variable_scale_difference (s t : Scalar) (a b : Section) :
    diff (NativeHyperbolicSectionCarrier.scale s a) (NativeHyperbolicSectionCarrier.scale t b)=
      NativeHyperbolicSectionCarrier.add (NativeHyperbolicSectionCarrier.scale (s-t) a)
        (NativeHyperbolicSectionCarrier.scale t (diff a b)) := by
  apply NativeHyperbolicSectionCarrier.evaluate_injective
  funext z
  simp only [evaluate_diff,NativeHyperbolicSectionCarrier.evaluate_add,
    NativeHyperbolicSectionCarrier.evaluate_scale]
  grind

theorem variable_scale_bound (s t : Scalar) (a b : Section) :
    energy (diff (NativeHyperbolicSectionCarrier.scale s a) (NativeHyperbolicSectionCarrier.scale t b)) ≤
      2*(norm (s-t)*energy a+norm t*energy (diff a b)) := by
  rw [variable_scale_difference]
  have h := energy_add_le (NativeHyperbolicSectionCarrier.scale (s-t) a)
    (NativeHyperbolicSectionCarrier.scale t (diff a b))
  simpa only [energy_scale] using h

theorem variable_scale_small (s t : Scalar) (a b : Section) (epsilon B C : Rat)
    (he : 0<epsilon) (hB : 0<B) (hC : 0<C)
    (ht : norm t≤B) (ha : energy a≤C)
    (hst : norm (s-t)<NativeCauchyScalars.productTolerance epsilon B C)
    (hab : energy (diff a b)<NativeCauchyScalars.productTolerance epsilon B C) :
    energy (diff (NativeHyperbolicSectionCarrier.scale s a) (NativeHyperbolicSectionCarrier.scale t b))<epsilon := by
  have hh := variable_scale_bound s t a b
  have hp := NativeCauchyScalars.productTolerance_positive epsilon B C he hB hC
  have h1 := Rat.mul_le_mul_of_nonneg_left ha (norm_nonneg (s-t))
  have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hst) (Rat.le_of_lt hC)
  have h3 := Rat.mul_le_mul_of_nonneg_right ht (energy_nonneg (diff a b))
  have h4 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hab) (Rat.le_of_lt hB)
  have hs := Rat.mul_lt_mul_of_pos_right (show 2*(B+C)<8*(B+C+1) by grind) hp
  have hc : 8*(B+C+1)*NativeCauchyScalars.productTolerance epsilon B C=epsilon := by
    unfold NativeCauchyScalars.productTolerance
    grind
  rw [hc] at hs
  grind

theorem cauchy_variable_scale {s : NativeCauchyScalars.Seq} {a : Seq}
    (hs : NativeCauchyScalars.Cauchy s) (ha : Cauchy a) :
    Cauchy (fun n => NativeHyperbolicSectionCarrier.scale (s n) (a n)) := by
  obtain ⟨B,hB,hBs⟩ := NativeCauchyScalars.cauchy_bounded hs
  obtain ⟨C,hC,N,hCa⟩ := cauchy_eventually_bounded ha
  intro epsilon he
  have hp := NativeCauchyScalars.productTolerance_positive epsilon B C he hB hC
  obtain ⟨M,hM⟩ := hs _ hp
  obtain ⟨L,hL⟩ := ha _ hp
  refine ⟨N+M+L,fun m n hm hn => ?_⟩
  exact variable_scale_small _ _ _ _ epsilon B C he hB hC (hBs n)
    (hCa m (by omega)) (hM m n (by omega) (by omega)) (hL m n (by omega) (by omega))

theorem equivalent_variable_scale {s t : NativeCauchyScalars.Seq} {a b : Seq}
    (ht : NativeCauchyScalars.Cauchy t) (ha : Cauchy a)
    (hst : NativeCauchyScalars.Equivalent s t) (hab : Equivalent a b) :
    Equivalent (fun n => NativeHyperbolicSectionCarrier.scale (s n) (a n))
      (fun n => NativeHyperbolicSectionCarrier.scale (t n) (b n)) := by
  obtain ⟨B,hB,hBt⟩ := NativeCauchyScalars.cauchy_bounded ht
  obtain ⟨C,hC,N,hCa⟩ := cauchy_eventually_bounded ha
  intro epsilon he
  have hp := NativeCauchyScalars.productTolerance_positive epsilon B C he hB hC
  obtain ⟨M,hM⟩ := hst _ hp
  obtain ⟨L,hL⟩ := hab _ hp
  refine ⟨N+M+L,fun n hn => ?_⟩
  exact variable_scale_small _ _ _ _ epsilon B C he hB hC (hBt n)
    (hCa n (by omega)) (hM n (by omega)) (hL n (by omega))

def sequenceCompletedScale (s : NativeCauchyScalars.Sequence) (a : Sequence) : Sequence :=
  ⟨fun n => NativeHyperbolicSectionCarrier.scale (s.values n) (a.values n),cauchy_variable_scale s.cauchy a.cauchy⟩

def completedScale : NativeCauchyScalars.CompletedScalar → CompletedSection → CompletedSection :=
  Quotient.lift₂ (fun s a => ofSequence (sequenceCompletedScale s a))
    (fun _ a t _ hst hab => Quotient.sound (equivalent_variable_scale t.cauchy a.cauchy hst hab))

theorem completedScale_ofSequence (s : NativeCauchyScalars.Sequence) (a : Sequence) :
    completedScale (NativeCauchyScalars.ofSequence s) (ofSequence a)=ofSequence (sequenceCompletedScale s a) := rfl

theorem completedScale_embed_scalar (s : Scalar) (a : CompletedSection) :
    completedScale (NativeCauchyScalars.embed s) a=scale s a := by
  refine Quotient.inductionOn a ?_
  intro a
  rfl

theorem completedScale_one (a : CompletedSection) : completedScale NativeCauchyScalars.one a=a := by
  rw [NativeCauchyScalars.one,completedScale_embed_scalar,scale_one]

theorem completedScale_mul (s t : NativeCauchyScalars.CompletedScalar) (a : CompletedSection) :
    completedScale (NativeCauchyScalars.mul s t) a=completedScale s (completedScale t a) := by
  refine Quotient.inductionOn s ?_
  intro s
  refine Quotient.inductionOn t ?_
  intro t
  refine Quotient.inductionOn a ?_
  intro a
  apply ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionCarrier.scale_mul _ _ _

theorem completedScale_add_scalar (s t : NativeCauchyScalars.CompletedScalar) (a : CompletedSection) :
    completedScale (NativeCauchyScalars.add s t) a=add (completedScale s a) (completedScale t a) := by
  refine Quotient.inductionOn s ?_
  intro s
  refine Quotient.inductionOn t ?_
  intro t
  refine Quotient.inductionOn a ?_
  intro a
  apply ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionCarrier.scale_add_scalar _ _ _

theorem completedScale_add (s : NativeCauchyScalars.CompletedScalar) (a b : CompletedSection) :
    completedScale s (add a b)=add (completedScale s a) (completedScale s b) := by
  refine Quotient.inductionOn s ?_
  intro s
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionCarrier.scale_add _ _ _

theorem evaluate_completedScale (s : NativeCauchyScalars.CompletedScalar) (a : CompletedSection) (z : BallPoint) :
    evaluate (completedScale s a) z=NativeCauchyScalars.mul s (evaluate a z) := by
  refine Quotient.inductionOn s ?_
  intro s
  refine Quotient.inductionOn a ?_
  intro a
  apply NativeCauchyScalars.ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionCarrier.evaluate_scale _ _ _

theorem pairing_completedScale_left (s : NativeCauchyScalars.CompletedScalar) (a b : CompletedSection) :
    pairing (completedScale s a) b=NativeCauchyScalars.mul (NativeCauchyScalars.star s) (pairing a b) := by
  refine Quotient.inductionOn s ?_
  intro s
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply NativeCauchyScalars.ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionPairing.pairing_scale_left _ _ _

theorem pairing_completedScale_right (s : NativeCauchyScalars.CompletedScalar) (a b : CompletedSection) :
    pairing a (completedScale s b)=NativeCauchyScalars.mul s (pairing a b) := by
  refine Quotient.inductionOn s ?_
  intro s
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply NativeCauchyScalars.ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionPairing.pairing_scale_right _ _ _

end Concise.NativeSectionCauchy
