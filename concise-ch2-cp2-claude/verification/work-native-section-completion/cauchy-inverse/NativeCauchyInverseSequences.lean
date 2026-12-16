import NativeCauchyScalars
import NativeCauchyInverseEstimates

/-! Inversion on nonzero Cauchy-equivalence classes is justified by a derived
positive tail lower bound. No bounded-away premise is assumed in the final
nonzero-Cauchy theorem. Null sequences are deliberately not inverted here. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeCauchyInverseSequences
open NativeGaussianRational (Scalar norm norm_nonneg)
open NativeCauchyScalars
open NativeCauchyInverseEstimates (norm_sub_zero norm_le_dist inverse_difference_small nonzero_of_lower)

def Away (f : Seq) : Prop := ∃ d : Rat, 0 < d ∧ ∃ N : Nat, ∀ n, N ≤ n → d ≤ norm (f n)

def inverseValues (f : Seq) : Seq := fun n => (f n)⁻¹

/-- A Cauchy sequence which is not equivalent to zero is eventually bounded
away from zero. Classical logic here decides a proposition about the whole
sequence; no positive bound or nondegeneracy law is imported. -/
theorem away_of_not_zero {f : Seq} (hf : Cauchy f) (hn : ¬ Equivalent f (constant 0)) : Away f := by
  classical
  apply Classical.byContradiction
  intro haway
  have hsmall (d : Rat) (hd : 0 < d) (N : Nat) : ∃ n, N ≤ n ∧ norm (f n) < d := by
    apply Classical.byContradiction
    intro hs
    apply haway
    refine ⟨d,hd,N,fun n hn => ?_⟩
    have hnot : ¬ norm (f n) < d := fun h => hs ⟨n,hn,h⟩
    grind only
  apply hn
  intro epsilon he
  have hd : 0 < epsilon/4 := by grind
  obtain ⟨N,hN⟩ := hf (epsilon/4) hd
  obtain ⟨m,hm,hmnorm⟩ := hsmall (epsilon/4) hd N
  refine ⟨N,fun n hn => ?_⟩
  have hdist := hN n m hn hm
  have hbound := norm_le_dist (f n) (f m)
  change norm (f n-0) < epsilon
  rw [norm_sub_zero]
  grind only

theorem inverse_cauchy_of_away {f : Seq} (hf : Cauchy f) (ha : Away f) : Cauchy (inverseValues f) := by
  obtain ⟨d,hd,N,hN⟩ := ha
  intro epsilon he
  have htol : 0 < epsilon*(d*d) := Rat.mul_pos he (Rat.mul_pos hd hd)
  obtain ⟨M,hM⟩ := hf (epsilon*(d*d)) htol
  refine ⟨N+M,fun m n hm hn => ?_⟩
  exact inverse_difference_small (f m) (f n) d epsilon hd
    (hN m (by omega)) (hN n (by omega)) (hM m n (by omega) (by omega))

theorem inverse_cauchy {f : Seq} (hf : Cauchy f) (hn : ¬ Equivalent f (constant 0)) :
    Cauchy (inverseValues f) := inverse_cauchy_of_away hf (away_of_not_zero hf hn)

theorem inverse_equivalent_of_lower {f g : Seq} (hfg : Equivalent f g)
    (d : Rat) (hd : 0 < d) (N M : Nat)
    (hf : ∀ n, N ≤ n → d ≤ norm (f n)) (hg : ∀ n, M ≤ n → d ≤ norm (g n)) :
    Equivalent (inverseValues f) (inverseValues g) := by
  intro epsilon he
  have htol : 0 < epsilon*(d*d) := Rat.mul_pos he (Rat.mul_pos hd hd)
  obtain ⟨L,hL⟩ := hfg (epsilon*(d*d)) htol
  refine ⟨N+M+L,fun n hn => ?_⟩
  exact inverse_difference_small (f n) (g n) d epsilon hd
    (hf n (by omega)) (hg n (by omega)) (hL n (by omega))

theorem inverse_equivalent_of_away {f g : Seq} (hfg : Equivalent f g) (hf : Away f) (hg : Away g) :
    Equivalent (inverseValues f) (inverseValues g) := by
  obtain ⟨d,hd,N,hN⟩ := hf
  obtain ⟨e,he,M,hM⟩ := hg
  by_cases hde : d ≤ e
  · exact inverse_equivalent_of_lower hfg d hd N M hN
      (fun n hn => Rat.le_trans hde (hM n hn))
  · have hed : e ≤ d := by grind only
    exact inverse_equivalent_of_lower hfg e he N M
      (fun n hn => Rat.le_trans hed (hN n hn)) hM

theorem inverse_equivalent {f g : Seq} (hf : Cauchy f) (hg : Cauchy g)
    (hnf : ¬ Equivalent f (constant 0)) (hng : ¬ Equivalent g (constant 0))
    (hfg : Equivalent f g) : Equivalent (inverseValues f) (inverseValues g) :=
  inverse_equivalent_of_away hfg (away_of_not_zero hf hnf) (away_of_not_zero hg hng)

theorem inverse_mul_equivalent_one {f : Seq} (hf : Cauchy f) (hn : ¬ Equivalent f (constant 0)) :
    Equivalent (fun n => inverseValues f n * f n) (constant 1) := by
  obtain ⟨d,hd,N,hN⟩ := away_of_not_zero hf hn
  apply equivalent_of_eventually_equal
  refine ⟨N,fun n hn => ?_⟩
  exact NativeGaussianRational.inv_mul_cancel (nonzero_of_lower hd (hN n hn))

theorem mul_inverse_equivalent_one {f : Seq} (hf : Cauchy f) (hn : ¬ Equivalent f (constant 0)) :
    Equivalent (fun n => f n * inverseValues f n) (constant 1) := by
  obtain ⟨d,hd,N,hN⟩ := away_of_not_zero hf hn
  apply equivalent_of_eventually_equal
  refine ⟨N,fun n hn => ?_⟩
  exact NativeGaussianRational.mul_inv_cancel (nonzero_of_lower hd (hN n hn))

end Concise.NativeCauchyInverseSequences
