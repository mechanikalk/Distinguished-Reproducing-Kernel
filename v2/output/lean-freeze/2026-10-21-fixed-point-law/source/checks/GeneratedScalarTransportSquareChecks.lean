import Drk.Papers.NoFreeParameters.GeneratedScalarTransportSquare

noncomputable section
open Drk.FPL GeneratedScalarTransportSquare

-- Conjugation is permitted. The first step may reverse the imaginary
-- scalar; it is the square that is forced to act trivially.
example :
    Complex.conjAe Complex.I = -Complex.I ∧
    Complex.conjAe (Complex.conjAe Complex.I) = Complex.I := by
  constructor
  · simp
  · exact complex_transport_square Complex.conjAe.toAlgHom Complex.I

-- The result applies to the algebra constructed from a real negative
-- quadratic, without response exhaustion or a complex geometric carrier.
example {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [Nontrivial A]
    (Q : A) (hQ : Q * Q = (-1 : ℝ) • (1 : A))
    (σ : Algebra.adjoin ℝ {Q} →ₐ[ℝ] Algebra.adjoin ℝ {Q})
    (a : Algebra.adjoin ℝ {Q}) : σ (σ a) = a := by
  exact generated_transport_square Q (ω := 1) (by norm_num) (by simpa using hQ) σ a

-- No surjectivity/injectivity of the label readout is needed.
example {X : Type*} (D : X → ℂ) (f : X → X)
    (h : ∀ x, D (f x) = star (D x)) (x : X) : D (f (f x)) = D x := by
  exact readout_square (AlgEquiv.refl) D f Complex.conjAe.toAlgHom h x

-- The nonzero witness is essential: zero readout satisfies both laws.
example :
    (∀ _x : Bool, (0 : ℂ) = Complex.conjAe 0) ∧ (0 : ℂ) = -0 := by
  simp

-- A genuine reversed nonzero square is excluded without specifying which
-- of the two real-algebra scalar transports is used.
example {X : Type*} (D : X → ℂ) (f : X → X) (σ : ℂ →ₐ[ℝ] ℂ)
    (h : ∀ x, D (f x) = σ (D x)) (x : X)
    (hreverse : D (f (f x)) = -D x) (hne : D x ≠ 0) : False :=
  no_reversed_square (AlgEquiv.refl) D f σ h x hreverse hne

#print axioms complex_transport_square
#print axioms transport_square
#print axioms generated_transport_square
#print axioms readout_square
#print axioms no_reversed_square
