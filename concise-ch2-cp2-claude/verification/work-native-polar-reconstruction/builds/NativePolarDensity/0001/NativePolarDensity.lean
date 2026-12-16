import NativeOutputSolution

/-! Generation and simultaneous passage to the existing Gaussian Cauchy
quotient. No continuity principle for arbitrary maps is imposed. A restricted
source relation needs representatives which satisfy that relation together. -/
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidenceDiagram
open NativeCompletedScalarAlgebra (Scalar)
open NativeCauchyScalars (Sequence ofSequence embed imag)
open NativeCauchyScalarCompleteness (Converges representative_converges limit_unique)

/-- The operations needed only at the finite generation stage. -/
structure ScalarGenerators (P : Scalar → Prop) : Prop where
  zero : P 0
  one : P 1
  imag : P NativeCauchyScalars.imag
  add : ∀ x y, P x → P y → P (x+y)
  neg : ∀ x, P x → P (-x)
  mul : ∀ x y, P x → P y → P (x*y)
  inv : ∀ x, x≠0 → P x → P x⁻¹

variable {P : Scalar → Prop}

theorem ScalarGenerators.natural (h : ScalarGenerators P) (n : Nat) : P (n : Scalar) := by
  induction n with
  | zero => exact h.zero
  | succ n ih =>
    change P (NativeCauchyScalars.natValue (n+1))
    rw [NativeCauchyScalars.natValue_succ]
    exact h.add _ _ ih h.one

theorem ScalarGenerators.integer (h : ScalarGenerators P) (z : Int) : P (z : Scalar) := by
  cases z with
  | ofNat n => exact h.natural n
  | negSucc n =>
    change P (NativeCauchyScalars.intValue (-(Int.ofNat (n+1))))
    rw [NativeCauchyScalars.intValue_neg]
    exact h.neg _ (h.natural (n+1))

/-- Only the positive integer denominator needs inversion. -/
theorem ScalarGenerators.rational (h : ScalarGenerators P) (q : Rat) :
    P (embed (NativeGaussianRational.ofRat q)) := by
  have he : embed (NativeGaussianRational.ofRat q) =
      (q.num : Scalar) * (q.den : Scalar)⁻¹ := by
    calc
      _ = embed (NativeGaussianRational.ofRat ((q.num : Rat) * (q.den : Rat)⁻¹)) :=
        congrArg (fun t => embed (NativeGaussianRational.ofRat t))
          (NativeGaussianFractionPresentation.numerator_denominator q).symm
      _ = _ := by
        rw [NativeGaussianFractionPresentation.ofRat_mul,NativeGaussianFractionPresentation.ofRat_inv]
        change embed ((q.num : NativeGaussianRational.Scalar) *
          (q.den : NativeGaussianRational.Scalar)⁻¹) = _
        rw [NativeCauchyScalars.embed_mul,NativeCauchyScalars.embed_inverse]
        rfl
  rw [he]
  exact h.mul _ _ (h.integer q.num)
    (h.inv _ (NativeCauchyScalars.cast_nat_ne_zero q.den_nz) (h.natural q.den))

theorem ScalarGenerators.gaussian (h : ScalarGenerators P) (a : NativeGaussianRational.Scalar) :
    P (embed a) := by
  have he := NativeGaussianFractionPresentation.evaluate_quote a
  simp only [NativeGaussianFractionPresentation.quote,NativeGaussianFractionPresentation.evaluate,
    NativeGaussianFractionPresentation.evaluate_rationalExpression,
    NativeGaussianFractionPresentation.embed_imag] at he
  rw [← he]
  exact h.add _ _ (h.rational a.re) (h.mul _ _ h.imag (h.rational a.im))

/-- One representative suffices to pass from its embedded terms to its class. -/
def GaussianPassage (P : Scalar → Prop) : Prop :=
  ∀ a : Sequence, (∀ n, P (embed (a.values n))) → P (ofSequence a)

/-- Both representatives are read at the same index. -/
def GaussianPassage₂ (R : Scalar → Scalar → Prop) : Prop :=
  ∀ a b : Sequence, (∀ n, R (embed (a.values n)) (embed (b.values n))) →
    R (ofSequence a) (ofSequence b)

theorem gaussian_extend (P : Scalar → Prop) (h : ∀ a, P (embed a))
    (hp : GaussianPassage P) (x : Scalar) : P x :=
  Quotient.inductionOn x fun a => hp a fun _ => h _

theorem gaussian_extend₂ (R : Scalar → Scalar → Prop)
    (h : ∀ a b, R (embed a) (embed b)) (hp : GaussianPassage₂ R)
    (x y : Scalar) : R x y :=
  Quotient.inductionOn₂ x y fun a b => hp a b fun _ => h _ _

theorem ScalarGenerators.all (h : ScalarGenerators P) (hp : GaussianPassage P) (x : Scalar) :
    P x := gaussian_extend P h.gaussian hp x

/-- Closure under actual convergence on the quotient suffices for passage. -/
theorem gaussian_passage_of_closed
    (h : ∀ (f : Nat → Scalar) x, Converges f x → (∀ n, P (f n)) → P x) :
    GaussianPassage P :=
  fun a => h _ _ (representative_converges a)

def ClosedScalarRelation (R : Scalar → Scalar → Prop) : Prop :=
  ∀ (f g : Nat → Scalar) x y, Converges f x → Converges g y →
    (∀ n, R (f n) (g n)) → R x y

theorem ClosedScalarRelation.passage {R : Scalar → Scalar → Prop}
    (h : ClosedScalarRelation R) : GaussianPassage₂ R :=
  fun a b => h _ _ _ _ (representative_converges a) (representative_converges b)

/-- Preservation of the specific limits of embedded Gaussian representatives. -/
def GaussianContinuous (f : Scalar → Scalar) : Prop :=
  ∀ a : Sequence, Converges (fun n => f (embed (a.values n))) (f (ofSequence a))

def GaussianContinuous₂ (f : Scalar → Scalar → Scalar) : Prop :=
  ∀ a b : Sequence, Converges (fun n => f (embed (a.values n)) (embed (b.values n)))
    (f (ofSequence a) (ofSequence b))

private theorem common_limit {f g : Nat → Scalar} {x y : Scalar}
    (hf : Converges f x) (hg : Converges g y) (h : ∀ n, f n=g n) : x=y := by
  have he : f=g := funext h
  exact limit_unique (he ▸ hf : Converges g x) hg

theorem gaussian_maps {f g : Scalar → Scalar} (hf : GaussianContinuous f)
    (hg : GaussianContinuous g) (he : ∀ a, f (embed a)=g (embed a)) (x : Scalar) :
    f x=g x :=
  gaussian_extend (fun t => f t=g t) he (fun a => common_limit (hf a) (hg a)) x

theorem gaussian_maps₂ {f g : Scalar → Scalar → Scalar} (hf : GaussianContinuous₂ f)
    (hg : GaussianContinuous₂ g) (he : ∀ a b, f (embed a) (embed b)=g (embed a) (embed b))
    (x y : Scalar) : f x y=g x y :=
  gaussian_extend₂ (fun t u => f t u=g t u) he (fun a b => common_limit (hf a b) (hg a b)) x y

/-- For a restricted domain, approximation must take place within the relation. -/
def GaussianApproximable (R : Scalar → Scalar → Prop) : Prop :=
  ∀ x y, R x y → ∃ a b : Sequence, ofSequence a=x ∧ ofSequence b=y ∧
    ∀ n, R (embed (a.values n)) (embed (b.values n))

theorem gaussian_preserves {R S : Scalar → Scalar → Prop} {f g : Scalar → Scalar}
    (hr : GaussianApproximable R) (hs : ClosedScalarRelation S)
    (hf : GaussianContinuous f) (hg : GaussianContinuous g)
    (h : ∀ a b, R (embed a) (embed b) → S (f (embed a)) (g (embed b)))
    (x y : Scalar) (hxy : R x y) : S (f x) (g y) := by
  obtain ⟨a,b,rfl,rfl,hab⟩ := hr x y hxy
  exact hs _ _ _ _ (hf a) (hg b) (fun n => h _ _ (hab n))

#print axioms ScalarGenerators.gaussian
#print axioms gaussian_extend
#print axioms gaussian_extend₂
#print axioms ScalarGenerators.all
#print axioms gaussian_passage_of_closed
#print axioms ClosedScalarRelation.passage
#print axioms gaussian_maps
#print axioms gaussian_maps₂
#print axioms gaussian_preserves
end Concise.NativeIncidenceDiagram
