import NativeSectionCauchySequences

/-! The energy-Cauchy quotient of the actual finite native sections. Its
evaluation and pairing take values in the constructed scalar Cauchy quotient.
No completeness or representation theorem is asserted merely by this quotient. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeSectionCauchy
open NativeGaussianRational (Scalar)
open NativeHyperbolicSectionCarrier (Section BallPoint)

structure Sequence where
  values : Seq
  cauchy : Cauchy values

def sequenceConstant (a : Section) : Sequence := ⟨constant a,constant_cauchy a⟩
def sequenceAdd (a b : Sequence) : Sequence :=
  ⟨fun n => NativeHyperbolicSectionCarrier.add (a.values n) (b.values n),cauchy_add a.cauchy b.cauchy⟩
def sequenceNeg (a : Sequence) : Sequence :=
  ⟨fun n => NativeHyperbolicSectionCarrier.neg (a.values n),cauchy_neg a.cauchy⟩
def sequenceScale (s : Scalar) (a : Sequence) : Sequence :=
  ⟨fun n => NativeHyperbolicSectionCarrier.scale s (a.values n),cauchy_scale s a.cauchy⟩

def sequenceSetoid : Setoid Sequence where
  r a b := Equivalent a.values b.values
  iseqv := ⟨fun a => equivalent_refl a.values,fun h => equivalent_symm h,fun h k => equivalent_trans h k⟩

def CompletedSection := Quotient sequenceSetoid
def ofSequence (a : Sequence) : CompletedSection := Quotient.mk _ a

theorem ofSequence_eq_iff (a b : Sequence) : ofSequence a=ofSequence b ↔ Equivalent a.values b.values :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound (s := sequenceSetoid) h⟩

theorem ofSequence_eq_of_values_eq (a b : Sequence) (h : a.values=b.values) : ofSequence a=ofSequence b :=
  (ofSequence_eq_iff a b).mpr (equivalent_of_equal h)

def embed (a : Section) : CompletedSection := ofSequence (sequenceConstant a)
def zero : CompletedSection := embed NativeHyperbolicSectionCarrier.zero

def add : CompletedSection → CompletedSection → CompletedSection :=
  Quotient.lift₂ (fun a b => ofSequence (sequenceAdd a b))
    (fun _ _ _ _ hac hbd => Quotient.sound (equivalent_add hac hbd))
def neg : CompletedSection → CompletedSection :=
  Quotient.lift (fun a => ofSequence (sequenceNeg a)) (fun _ _ h => Quotient.sound (equivalent_neg h))
def scale (s : Scalar) : CompletedSection → CompletedSection :=
  Quotient.lift (fun a => ofSequence (sequenceScale s a))
    (fun _ _ h => Quotient.sound (equivalent_scale s h))

def evaluationSequence (a : Sequence) (z : BallPoint) : NativeCauchyScalars.Sequence :=
  ⟨fun n => NativeHyperbolicSectionCarrier.evaluate (a.values n) z,evaluation_cauchy a.cauchy z⟩

def evaluate (a : CompletedSection) (z : BallPoint) : NativeCauchyScalars.CompletedScalar :=
  Quotient.lift (fun a => NativeCauchyScalars.ofSequence (evaluationSequence a z))
    (fun _ _ h => (NativeCauchyScalars.ofSequence_eq_iff _ _).mpr (evaluation_equivalent h z)) a

def pairingSequence (a b : Sequence) : NativeCauchyScalars.Sequence :=
  ⟨fun n => NativeHyperbolicSectionPairing.pairing (a.values n) (b.values n),pairing_cauchy a.cauchy b.cauchy⟩

def pairing : CompletedSection → CompletedSection → NativeCauchyScalars.CompletedScalar :=
  Quotient.lift₂ (fun a b => NativeCauchyScalars.ofSequence (pairingSequence a b))
    (fun _ b c _ hac hbd => (NativeCauchyScalars.ofSequence_eq_iff _ _).mpr
      (pairing_equivalent c.cauchy b.cauchy hac hbd))

theorem embed_injective {a b : Section} (h : embed a=embed b) : a=b :=
  (constant_equivalent_iff a b).mp ((ofSequence_eq_iff _ _).mp h)

theorem add_ofSequence (a b : Sequence) : add (ofSequence a) (ofSequence b)=ofSequence (sequenceAdd a b) := rfl
theorem neg_ofSequence (a : Sequence) : neg (ofSequence a)=ofSequence (sequenceNeg a) := rfl
theorem scale_ofSequence (s : Scalar) (a : Sequence) : scale s (ofSequence a)=ofSequence (sequenceScale s a) := rfl
theorem evaluate_ofSequence (a : Sequence) (z : BallPoint) :
    evaluate (ofSequence a) z=NativeCauchyScalars.ofSequence (evaluationSequence a z) := rfl
theorem pairing_ofSequence (a b : Sequence) :
    pairing (ofSequence a) (ofSequence b)=NativeCauchyScalars.ofSequence (pairingSequence a b) := rfl

theorem embed_add (a b : Section) : embed (NativeHyperbolicSectionCarrier.add a b)=add (embed a) (embed b) := rfl
theorem embed_neg (a : Section) : embed (NativeHyperbolicSectionCarrier.neg a)=neg (embed a) := rfl
theorem embed_scale (s : Scalar) (a : Section) : embed (NativeHyperbolicSectionCarrier.scale s a)=scale s (embed a) := rfl
theorem evaluate_embed (a : Section) (z : BallPoint) :
    evaluate (embed a) z=NativeCauchyScalars.embed (NativeHyperbolicSectionCarrier.evaluate a z) := rfl
theorem pairing_embed (a b : Section) :
    pairing (embed a) (embed b)=NativeCauchyScalars.embed (NativeHyperbolicSectionPairing.pairing a b) := rfl

theorem add_assoc (a b c : CompletedSection) : add (add a b) c=add a (add b c) := by
  refine Quotient.inductionOn₃ a b c ?_
  intro a b c
  apply ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionCarrier.add_assoc _ _ _

theorem add_comm (a b : CompletedSection) : add a b=add b a := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionCarrier.add_comm _ _

theorem zero_add (a : CompletedSection) : add zero a=a := by
  refine Quotient.inductionOn a ?_
  intro a
  apply ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionCarrier.zero_add _

theorem add_zero (a : CompletedSection) : add a zero=a := by rw [add_comm,zero_add]

theorem neg_add (a : CompletedSection) : add (neg a) a=zero := by
  refine Quotient.inductionOn a ?_
  intro a
  apply ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionCarrier.neg_add _

theorem scale_one (a : CompletedSection) : scale 1 a=a := by
  refine Quotient.inductionOn a ?_
  intro a
  apply ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionCarrier.scale_one _

theorem scale_mul (s t : Scalar) (a : CompletedSection) : scale (s*t) a=scale s (scale t a) := by
  refine Quotient.inductionOn a ?_
  intro a
  apply ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionCarrier.scale_mul _ _ _

theorem scale_add_scalar (s t : Scalar) (a : CompletedSection) :
    scale (s+t) a=add (scale s a) (scale t a) := by
  refine Quotient.inductionOn a ?_
  intro a
  apply ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionCarrier.scale_add_scalar _ _ _

theorem scale_add (s : Scalar) (a b : CompletedSection) : scale s (add a b)=add (scale s a) (scale s b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionCarrier.scale_add _ _ _

theorem evaluate_zero (z : BallPoint) : evaluate zero z=NativeCauchyScalars.zero := rfl

theorem evaluate_add (a b : CompletedSection) (z : BallPoint) :
    evaluate (add a b) z=NativeCauchyScalars.add (evaluate a z) (evaluate b z) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply NativeCauchyScalars.ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionCarrier.evaluate_add _ _ _

theorem evaluate_neg_completed (a : CompletedSection) (z : BallPoint) :
    evaluate (neg a) z=NativeCauchyScalars.neg (evaluate a z) := by
  refine Quotient.inductionOn a ?_
  intro a
  apply NativeCauchyScalars.ofSequence_eq_of_values_eq
  funext n
  exact Concise.NativeSectionCauchy.evaluate_neg _ _

theorem evaluate_scale (s : Scalar) (a : CompletedSection) (z : BallPoint) :
    evaluate (scale s a) z=NativeCauchyScalars.mul (NativeCauchyScalars.embed s) (evaluate a z) := by
  refine Quotient.inductionOn a ?_
  intro a
  apply NativeCauchyScalars.ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionCarrier.evaluate_scale _ _ _

theorem pairing_hermitian (a b : CompletedSection) : NativeCauchyScalars.star (pairing a b)=pairing b a := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply NativeCauchyScalars.ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionPairing.pairing_hermitian _ _

theorem pairing_add_left (a b c : CompletedSection) :
    pairing (add a b) c=NativeCauchyScalars.add (pairing a c) (pairing b c) := by
  refine Quotient.inductionOn₃ a b c ?_
  intro a b c
  apply NativeCauchyScalars.ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionPairing.pairing_add_left _ _ _

theorem pairing_add_right (a b c : CompletedSection) :
    pairing a (add b c)=NativeCauchyScalars.add (pairing a b) (pairing a c) := by
  refine Quotient.inductionOn₃ a b c ?_
  intro a b c
  apply NativeCauchyScalars.ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionPairing.pairing_add_right _ _ _

theorem pairing_scale_left (s : Scalar) (a b : CompletedSection) :
    pairing (scale s a) b=NativeCauchyScalars.mul (NativeCauchyScalars.embed (NativeGaussianRational.star s)) (pairing a b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply NativeCauchyScalars.ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionPairing.pairing_scale_left _ _ _

theorem pairing_scale_right (s : Scalar) (a b : CompletedSection) :
    pairing a (scale s b)=NativeCauchyScalars.mul (NativeCauchyScalars.embed s) (pairing a b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  apply NativeCauchyScalars.ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionPairing.pairing_scale_right _ _ _

def coherent (z : BallPoint) : CompletedSection := embed (NativeHyperbolicSectionCarrier.coherent z)

theorem reproducing (z : BallPoint) (a : CompletedSection) : pairing (coherent z) a=evaluate a z := by
  refine Quotient.inductionOn a ?_
  intro a
  apply NativeCauchyScalars.ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionPairing.reproducing _ _

theorem kernel_gram (z w : BallPoint) :
    pairing (coherent z) (coherent w)=NativeCauchyScalars.embed (NativeHyperbolicKernelPositive.kernel z.val w.val) := by
  exact congrArg NativeCauchyScalars.embed (NativeHyperbolicSectionPairing.kernel_gram z w)

end Concise.NativeSectionCauchy
