import NativeGaussianFieldUniversality

/-! Rigidity of the constructed Gaussian rational field. Unital ring maps are
shown to preserve inverse and then determined by their image of i. Identity
and conjugation are concrete maps with all preservation conditions proved. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeGaussianEndomorphisms
open NativeGaussianRational NativeGaussianFractionPresentation

structure Endomorphism where
  toFun : Scalar → Scalar
  map_one : toFun one = one
  map_add : ∀ a b, toFun (add a b) = add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (mul a b) = mul (toFun a) (toFun b)

instance : CoeFun Endomorphism (fun _ => Scalar → Scalar) := ⟨Endomorphism.toFun⟩

@[ext] theorem Endomorphism.ext {f g : Endomorphism} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

theorem map_zero (f : Endomorphism) : f zero = zero := by
  have h := f.map_add zero zero
  rw [zero_add] at h
  change f zero = f zero + f zero at h
  change f zero = 0
  grind

theorem map_neg (f : Endomorphism) (a : Scalar) : f (neg a) = neg (f a) := by
  have h := f.map_add (neg a) a
  rw [neg_add,map_zero] at h
  change 0 = f (neg a) + f a at h
  change f (neg a) = -f a
  grind

theorem map_inv (f : Endomorphism) (a : Scalar) : f (inv a) = inv (f a) := by
  by_cases ha : a = zero
  · rw [ha,inv_zero,map_zero,inv_zero]
  · apply inverse_unique
    rw [← f.map_mul,mul_inv_cancel ha,f.map_one]

theorem map_nat (f : Endomorphism) (n : Nat) : f (n : Scalar) = (n : Scalar) := by
  induction n with
  | zero => exact map_zero f
  | succ n hn =>
    change f (natValue n) = natValue n at hn
    change f (natValue (n+1)) = natValue (n+1)
    rw [natValue_succ,f.map_add,hn,f.map_one]

theorem map_int (f : Endomorphism) (n : Int) : f (n : Scalar) = (n : Scalar) := by
  cases n with
  | ofNat n => exact map_nat f n
  | negSucc n =>
    have hn : ((Int.negSucc n : Int) : Scalar) = neg ((n+1 : Nat) : Scalar) := by
      change intValue (-Int.ofNat (n+1)) = neg (natValue (n+1))
      rw [intValue_neg]
      rfl
    rw [hn,map_neg,map_nat]

theorem integer_decomposition (a b : Int) :
    embedInteger (a,b) = add (a : Scalar) (mul imag (b : Scalar)) := by
  change embedInteger (a,b) = add (ofRat (a : Rat)) (mul imag (ofRat (b : Rat)))
  apply Scalar.ext <;> simp only [embedInteger,add,mul,imag,ofRat] <;> grind

/-- Once the orientation generator is fixed, all fractions are forced. -/
theorem endomorphisms_ext (f g : Endomorphism) (hi : f imag = g imag) : f = g := by
  apply Endomorphism.ext
  apply NativeGaussianFieldUniversality.maps_ext add mul inv f g
    f.map_add f.map_mul (map_inv f) g.map_add g.map_mul (map_inv g)
  intro a
  change f (embedInteger (NativeDatumGaussianQuotient.coefficients a)) =
    g (embedInteger (NativeDatumGaussianQuotient.coefficients a))
  rw [integer_decomposition,f.map_add,g.map_add,f.map_mul,g.map_mul,
    map_int,map_int,map_int,map_int,hi]

def identity : Endomorphism where
  toFun := id
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

def conjugation : Endomorphism where
  toFun := star
  map_one := star_one
  map_add := star_add
  map_mul := star_mul

theorem fixing_imaginary_is_identity (f : Endomorphism) (hi : f imag = imag) : f = identity :=
  endomorphisms_ext f identity hi

theorem reversing_imaginary_is_conjugation (f : Endomorphism) (hi : f imag = neg imag) :
    f = conjugation := endomorphisms_ext f conjugation (hi.trans star_imag.symm)

theorem imaginary_image_square (f : Endomorphism) : mul (f imag) (f imag) = neg one := by
  rw [← f.map_mul,imag_square,map_neg,f.map_one]

theorem imaginary_image (f : Endomorphism) : f imag = imag ∨ f imag = neg imag := by
  have hs := imaginary_image_square f
  have hi := imag_square
  change f imag * f imag = -(1 : Scalar) at hs
  change imag * imag = -(1 : Scalar) at hi
  have hz : (f imag - imag) * (f imag + imag) = 0 := by grind
  have h := (mul_eq_zero_iff _ _).mp hz
  cases h with
  | inl h => left; change f imag - imag = 0 at h; grind
  | inr h => right; change f imag + imag = 0 at h; change f imag = -imag; grind

/-- Exhaustive classification, without injectivity or inverse preservation
assumed in the input map structure. -/
theorem classify (f : Endomorphism) : f = identity ∨ f = conjugation := by
  cases imaginary_image f with
  | inl h => exact Or.inl (fixing_imaginary_is_identity f h)
  | inr h => exact Or.inr (reversing_imaginary_is_conjugation f h)

theorem identity_ne_conjugation : identity ≠ conjugation := by
  intro h
  have hi := congrArg (fun f : Endomorphism => (f imag).im) h
  change (1 : Rat) = -1 at hi
  grind

theorem involutive (f : Endomorphism) (a : Scalar) : f (f a) = a := by
  cases classify f with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; exact star_involutive a

theorem injective (f : Endomorphism) {a b : Scalar} (h : f a = f b) : a = b := by
  have hh := congrArg f h
  rw [involutive,involutive] at hh
  exact hh

theorem surjective (f : Endomorphism) (a : Scalar) : ∃ b, f b = a := ⟨f a,involutive f a⟩

/-- All concrete maps in the classification preserve the actual inverse. -/
theorem classified_inverse_laws :
    (∀ a, identity (inv a) = inv (identity a)) ∧
    (∀ a, conjugation (inv a) = inv (conjugation a)) :=
  ⟨map_inv identity,map_inv conjugation⟩

end Concise.NativeGaussianEndomorphisms
