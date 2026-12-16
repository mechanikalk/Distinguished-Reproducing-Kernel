import NativePolarDensity

/-! Simultaneous approximation inside compact incidence. The negative
overlap of arbitrary representatives tends to one, so its reciprocal
normalizes the first point along a common tail. The two limits are
unchanged. No density hypothesis on the incidence locus is required. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram
open NativeSelection NativeCompletedScalarAlgebra
open NativeRelationSelection (orthogonal)
open NativeCauchyScalars (Sequence ofSequence embed sequenceNeg sequenceAdd sequenceMul sequenceStar)
open NativeCauchyScalarCompleteness (Converges representative_converges)

def gaussianPoint (a b : NativeGaussianRational.Scalar) : Vec 2 := vec (embed a) (embed b)

def GaussianEdges (P : Vec 2 → Vec 2 → Prop) : Prop :=
  ∀ a b c d, orthogonal (gaussianPoint a b) (gaussianPoint c d) →
    P (gaussianPoint a b) (gaussianPoint c d)

/-- Only Gaussian pairs, with one common index, are required as inputs. -/
def PolarPassage (P : Vec 2 → Vec 2 → Prop) : Prop :=
  ∀ a b c d : Sequence,
    (∀ n, P (gaussianPoint (a.values n) (b.values n))
      (gaussianPoint (c.values n) (d.values n))) →
    P (vec (ofSequence a) (ofSequence b)) (vec (ofSequence c) (ofSequence d))

private theorem tail_equiv (a : Sequence) (N : Nat) :
    NativeCauchyScalars.Equivalent a.values (fun n => a.values (max N n)) :=
  NativeCauchyScalars.equivalent_of_eventually_equal
    ⟨N,fun _ hn => congrArg a.values (Nat.max_eq_right hn).symm⟩

private def commonTail (a : Sequence) (N : Nat) : Sequence :=
  ⟨fun n => a.values (max N n),NativeCauchyScalars.cauchy_of_equivalent a.cauchy (tail_equiv a N)⟩

private theorem tail_class (a : Sequence) (N : Nat) :
    ofSequence (commonTail a N)=ofSequence a :=
  ((NativeCauchyScalars.ofSequence_eq_iff a (commonTail a N)).mpr (tail_equiv a N)).symm

private theorem normalize_tail (t : Sequence) (ht : ofSequence t=1) :
    ∃ r : Sequence, ofSequence r=1 ∧ ∃ N, ∀ n, N≤n → r.values n*t.values n=1 := by
  have hn : ¬ NativeCauchyScalars.Equivalent t.values (NativeCauchyScalars.constant 0) := by
    intro hz
    have h : ofSequence t=0 :=
      (NativeCauchyScalars.ofSequence_eq_iff t (NativeCauchyScalars.sequenceConstant 0)).mpr hz
    exact zero_ne_one (h.symm.trans ht)
  obtain ⟨δ,hδ,N,hN⟩ := NativeCauchyInverseSequences.away_of_not_zero t.cauchy hn
  refine ⟨NativeCauchyScalarInverse.sequenceInverse t,?_,N,?_⟩
  · change NativeCauchyScalarInverse.inverse (ofSequence t)=1
    rw [ht]
    exact NativeCauchyScalarInverse.inverse_one
  · intro n h
    change NativeCauchyTotalInverseValues.values t.values n*t.values n=1
    rw [NativeCauchyTotalInverseValues.values_of_nonzero hn]
    exact NativeGaussianRational.inv_mul_cancel
      (NativeCauchyInverseEstimates.nonzero_of_lower hδ (hN n h))

private theorem representative_pair (x : Vec 2) :
    ∃ a b : Sequence, vec (ofSequence a) (ofSequence b)=x := by
  obtain ⟨a,ha⟩ := Quotient.exists_rep (x 0)
  obtain ⟨b,hb⟩ := Quotient.exists_rep (x 1)
  exact ⟨a,b,vec_ext _ _ ha hb⟩

theorem polar_approximation (x y : Vec 2) (h : orthogonal x y) :
    ∃ a b c d : Sequence,
      vec (ofSequence a) (ofSequence b)=x ∧ vec (ofSequence c) (ofSequence d)=y ∧
      ∀ n, orthogonal (gaussianPoint (a.values n) (b.values n))
        (gaussianPoint (c.values n) (d.values n)) := by
  obtain ⟨a,b,rfl⟩ := representative_pair x
  obtain ⟨c,d,rfl⟩ := representative_pair y
  let t := sequenceNeg (sequenceAdd (sequenceMul a (sequenceStar c)) (sequenceMul b (sequenceStar d)))
  have ht : ofSequence t=1 := by
    unfold orthogonal at h
    rw [overlap_two] at h
    change 1+(ofSequence a*star (ofSequence c)+ofSequence b*star (ofSequence d))=0 at h
    change -(ofSequence a*star (ofSequence c)+ofSequence b*star (ofSequence d))=1
    grind only
  obtain ⟨r,hr,N,hN⟩ := normalize_tail t ht
  refine ⟨commonTail (sequenceMul r a) N,commonTail (sequenceMul r b) N,
    commonTail c N,commonTail d N,?_,?_,?_⟩
  · rw [tail_class,tail_class]
    change vec (ofSequence r*ofSequence a) (ofSequence r*ofSequence b)=_
    rw [hr]
    exact congrArg₂ vec (NativeCauchyScalars.one_mul (ofSequence a))
      (NativeCauchyScalars.one_mul (ofSequence b))
  · rw [tail_class,tail_class]
  · intro n
    let j := max N n
    have hj := hN j (Nat.le_max_left _ _)
    change r.values j * -(a.values j * NativeGaussianRational.star (c.values j) +
      b.values j * NativeGaussianRational.star (d.values j))=1 at hj
    unfold orthogonal
    rw [overlap_two]
    change embed (1+(r.values j*a.values j*NativeGaussianRational.star (c.values j) +
      r.values j*b.values j*NativeGaussianRational.star (d.values j)))=embed 0
    apply congrArg embed
    grind only

theorem polar_extend {P : Vec 2 → Vec 2 → Prop} (h : GaussianEdges P) (hp : PolarPassage P)
    (x y : Vec 2) (hxy : orthogonal x y) : P x y := by
  obtain ⟨a,b,c,d,rfl,rfl,hab⟩ := polar_approximation x y hxy
  exact hp a b c d (fun n => h _ _ _ _ (hab n))

/-- Ordinary coordinatewise sequential closure gives the needed restricted passage. -/
theorem polar_passage_of_closed {P : Vec 2 → Vec 2 → Prop}
    (h : ∀ (a b c d : Nat → Scalar) p q r s,
      Converges a p → Converges b q → Converges c r → Converges d s →
      (∀ n, P (vec (a n) (b n)) (vec (c n) (d n))) → P (vec p q) (vec r s)) :
    PolarPassage P :=
  fun a b c d => h _ _ _ _ _ _ _ _ (representative_converges a)
    (representative_converges b) (representative_converges c) (representative_converges d)

#print axioms polar_approximation
#print axioms polar_extend
#print axioms polar_passage_of_closed
end Concise.NativeIncidenceDiagram
