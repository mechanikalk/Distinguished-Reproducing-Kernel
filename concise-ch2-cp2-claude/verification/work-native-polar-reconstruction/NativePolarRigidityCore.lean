import NativePolarDensity
import NativePolarInside

/-! The imaginary unit has two possible images. That determines the
action on all Gaussian rationals and fixes the radius in each test. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram
open NativeCompletedScalarAlgebra
open NativeCauchyScalars (imag embed)
open NativeGaussianRational (ofRat)
namespace ScalarSymmetry

theorem identity : ScalarSymmetry id :=
  ⟨fun h => h,fun x => ⟨x,rfl⟩,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

theorem conjugation : ScalarSymmetry star :=
  ⟨fun {x y} h => (star_involutive x).symm.trans ((congrArg star h).trans (star_involutive y)),
    fun x => ⟨star x,star_involutive x⟩,star_zero,star_one,star_add,star_mul,fun _ => rfl⟩

variable {σ τ : Scalar → Scalar} (h : ScalarSymmetry σ)
include h

theorem neg (x : Scalar) : σ (-x)= -σ x := by
  have hx : x+ -x=0 := by grind only
  have he := congrArg σ hx
  rw [h.add,h.zero] at he
  grind only

theorem sub (x y : Scalar) : σ (x-y)=σ x-σ y := by
  change σ (x+ -y)=σ x+ -σ y
  rw [h.add,h.neg]

theorem inv (x : Scalar) (hx : x≠0) : σ (x⁻¹)=(σ x)⁻¹ := by
  have hz : σ x≠0 := fun e => hx (h.inj (e.trans h.zero.symm))
  apply NativeCauchyScalarInverse.inverse_unique _ _ hz
  change σ x*σ (x⁻¹)=1
  rw [← h.mul,show x*x⁻¹=1 from NativeCauchyScalarInverse.mul_inverse_cancel x hx,h.one]

theorem imag_cases : σ imag=imag ∨ σ imag=star imag := by
  have hi : imag*imag= -1 := NativeCauchyScalars.imag_square
  have he := congrArg σ hi
  rw [h.mul,h.neg,h.one] at he
  have hf : (σ imag-imag)*(σ imag+imag)=0 := by grind only
  rw [show star imag= -imag from NativeCauchyScalars.star_imag]
  rcases (mul_eq_zero_iff _ _).mp hf with hp|hp
  · exact .inl (by grind only)
  · exact .inr (by grind only)

theorem agreement (k : ScalarSymmetry τ) (hi : σ imag=τ imag) :
    ScalarGenerators (fun x => σ x=τ x) := by
  refine ⟨h.zero.trans k.zero.symm,h.one.trans k.one.symm,hi,?_,?_,?_,?_⟩
  · intro x y hx hy
    rw [h.add,k.add,hx,hy]
  · intro x hx
    rw [h.neg,k.neg,hx]
  · intro x y hx hy
    rw [h.mul,k.mul,hx,hy]
  · intro x hx he
    rw [h.inv x hx,k.inv x hx,he]

theorem gaussian_cases :
    (∀ a, σ (embed a)=embed a) ∨ ∀ a, σ (embed a)=star (embed a) := by
  rcases h.imag_cases with hi|hi
  · exact .inl (h.agreement identity hi).gaussian
  · exact .inr (h.agreement conjugation hi).gaussian

theorem fixes_rational (q : Rat) : σ (embed (ofRat q))=embed (ofRat q) := by
  rcases h.gaussian_cases with hs|hs
  · exact hs _
  · exact (hs _).trans (congrArg embed (NativeGaussianRational.star_ofRat q))

/-- The second squared norm is transported in either direction by the symmetry. -/
theorem inside_iff (x y : Scalar) (ε : Rat) : Inside (σ x) (σ y) ε ↔ Inside x y ε := by
  have test (w : Scalar) :
      star (σ x-σ y)*(σ x-σ y)+star (σ w)*σ w=embed (ofRat ε) ↔
      star (x-y)*(x-y)+star w*w=embed (ofRat ε) := by
    have he : σ (star (x-y)*(x-y)+star w*w)=σ (embed (ofRat ε)) ↔
        star (x-y)*(x-y)+star w*w=embed (ofRat ε) := ⟨h.inj,congrArg σ⟩
    rw [h.add,h.mul,h.mul,h.conjugate,h.conjugate,h.sub,h.fixes_rational] at he
    exact he
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨w,rfl⟩ := h.onto z
    exact ⟨w,(test w).mp hz⟩
  · rintro ⟨w,hw⟩
    exact ⟨σ w,(test w).mpr hw⟩

#print axioms identity
#print axioms conjugation
#print axioms imag_cases
#print axioms gaussian_cases
#print axioms fixes_rational
#print axioms inside_iff
end ScalarSymmetry
end Concise.NativeIncidenceDiagram
