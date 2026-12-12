import NativeSectionEvaluation

/-! The image is characterized using only finite native kernel rows, their
energy differences, and pointwise scalar limits. The completed pairing is
uniquely determined by reproduction, left sesquilinearity on Gaussian
coefficients, and sequential continuity in the left argument. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeSectionCompleteness
open NativeHyperbolicSectionCarrier (Section BallPoint Row ofRows response)
open NativeSectionCauchy
open NativeCauchyScalars (CompletedScalar)

/-- No completed section occurs in this condition on the function. -/
def IsKernelLimit (f : BallPoint → CompletedScalar) : Prop :=
  ∃ rows : Nat → List Row, Cauchy (fun n => ofRows (rows n)) ∧
    ∀ z, NativeCauchyScalarCompleteness.Converges
      (fun n => NativeCauchyScalars.embed (response (rows n) z)) (f z)

theorem evaluate_isKernelLimit (x : CompletedSection) : IsKernelLimit (evaluate x) := by
  classical
  obtain ⟨a,ha⟩ := Quotient.exists_rep x
  let rows : Nat → List Row := fun n => Classical.choose (Quotient.exists_rep (a.values n))
  have hrows : (fun n => ofRows (rows n)) = a.values :=
    funext fun n => Classical.choose_spec (Quotient.exists_rep (a.values n))
  refine ⟨rows,hrows.symm ▸ a.cauchy,fun z => ?_⟩
  change NativeCauchyScalarCompleteness.Converges
    (fun n => NativeCauchyScalars.embed (NativeHyperbolicSectionCarrier.evaluate (ofRows (rows n)) z))
    (evaluate x z)
  have hval : ∀ n, ofRows (rows n) = a.values n := fun n => congrFun hrows n
  simp only [hval,← ha]
  exact evaluation_converges a z

theorem isKernelLimit_iff (f : BallPoint → CompletedScalar) :
    IsKernelLimit f ↔ ∃ x : CompletedSection, evaluate x=f ∧ ∀ y, evaluate y=f → y=x := by
  constructor
  · rintro ⟨rows,hc,hl⟩
    let a : Sequence := ⟨fun n => ofRows (rows n),hc⟩
    have h : evaluate (ofSequence a) = f :=
      funext fun z => NativeCauchyScalarCompleteness.limit_unique (evaluation_converges a z) (hl z)
    exact ⟨ofSequence a,h,fun y hy => evaluate_injective y _ (hy.trans h.symm)⟩
  · rintro ⟨x,hx,_⟩
    rw [← hx]
    exact evaluate_isKernelLimit x

/-- Pointwise equality of limits detects exactly the energy relation on Cauchy rows. -/
theorem equivalent_iff_same_values (a b : Sequence) :
    Equivalent a.values b.values ↔
      ∀ z, NativeCauchyScalars.Equivalent (evaluationSequence a z).values
        (evaluationSequence b z).values := by
  rw [← ofSequence_eq_iff,ext_iff]
  simp only [evaluate_ofSequence,NativeCauchyScalars.ofSequence_eq_iff]

/-- Candidate conditions for uniqueness. Only continuity with the second
argument held fixed and only Gaussian scalars are needed. -/
def ContinuousReproducing (B : CompletedSection → CompletedSection → CompletedScalar) : Prop :=
  (∀ a b c, B (add a b) c = NativeCauchyScalars.add (B a c) (B b c)) ∧
  (∀ s a b, B (scale s a) b = NativeCauchyScalars.mul
    (NativeCauchyScalars.embed (NativeGaussianRational.star s)) (B a b)) ∧
  (∀ z a, B (coherent z) a = evaluate a z) ∧
  (∀ (f : Nat → CompletedSection) x b, Converges f x →
    NativeCauchyScalarCompleteness.Converges (fun n => B (f n) b) (B x b))

theorem pairing_continuous_reproducing : ContinuousReproducing pairing :=
  ⟨pairing_add_left,pairing_scale_left,reproducing,fun _ _ b h => pairing_converges_left b h⟩

theorem pairing_unique (B : CompletedSection → CompletedSection → CompletedScalar)
    (h : ContinuousReproducing B) : B=pairing := by
  obtain ⟨hadd,hscale,hrep,hcont⟩ := h
  have hz : ∀ b, B zero b = NativeCauchyScalars.zero := by
    intro b
    have hh := hadd zero zero b
    rw [zero_add] at hh
    have hk := congrArg (NativeCauchyScalars.add (NativeCauchyScalars.neg (B zero b))) hh
    rw [← NativeCauchyScalars.add_assoc,NativeCauchyScalars.neg_add,NativeCauchyScalars.zero_add] at hk
    exact hk.symm
  have hfinite : ∀ (a : Section) b, B (embed a) b = pairing (embed a) b := by
    intro a b
    refine Quotient.inductionOn a ?_
    intro rows
    change B (embed (ofRows rows)) b = pairing (embed (ofRows rows)) b
    induction rows with
    | nil => exact (hz b).trans (pairing_zero_left b).symm
    | cons r rows ih =>
      rw [NativeHyperbolicSectionCarrier.ofRows_cons,embed_add,embed_scale,
        hadd,hscale,pairing_add_left,pairing_scale_left,ih]
      have he : B (embed (NativeHyperbolicSectionCarrier.coherent r.2)) b =
          pairing (embed (NativeHyperbolicSectionCarrier.coherent r.2)) b :=
        (hrep r.2 b).trans (reproducing r.2 b).symm
      rw [he]
  funext x b
  obtain ⟨a,ha⟩ := Quotient.exists_rep x
  rw [← ha]
  have hc := hcont _ _ b (representative_converges a)
  simp only [hfinite] at hc
  exact NativeCauchyScalarCompleteness.limit_unique hc
    (pairing_converges_left b (representative_converges a))

theorem unique_continuous_reproducing :
    ∃ B, ContinuousReproducing B ∧ ∀ D, ContinuousReproducing D → D=B :=
  ⟨pairing,pairing_continuous_reproducing,pairing_unique⟩

end Concise.NativeSectionCompleteness
