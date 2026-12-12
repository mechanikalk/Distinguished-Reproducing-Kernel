import NativeCauchyScalarUniformity

/-! Completeness of the concrete quotient for its rational uniform structure.
For a Cauchy sequence of classes, choose Gaussian-rational approximants at
shrinking rational radii, prove these form an ordinary Cauchy sequence, and
use its actual quotient class as the limit. No completeness premise is used. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeCauchyScalarCompleteness
open NativeGaussianRational (Scalar norm)
open NativeCauchyScalars

/-- A concrete rational tolerance tending to zero. -/
def radius (n : Nat) : Rat := 1/((n : Rat)+1)

theorem radius_positive (n : Nat) : 0 < radius n := by
  have hn : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have hp : 0 < (n : Rat)+1 := by grind
  exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr hp)

theorem exists_nat_above (a : Rat) : ∃ N : Nat, a < (N : Rat) := by
  let N := a.ceil.toNat+1
  have hi : a.ceil < (N : Int) := by dsimp [N]; omega
  have hr : (a.ceil : Rat) < (N : Rat) := by
    have h := Rat.intCast_lt_intCast.mpr hi
    simpa only [Rat.intCast_natCast] using h
  have ha : a ≤ (a.ceil : Rat) := Rat.le_ceil
  exact ⟨N,by grind⟩

theorem radius_small (epsilon : Rat) (he : 0 < epsilon) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → radius n < epsilon := by
  obtain ⟨N,hN⟩ := exists_nat_above (1/epsilon)
  refine ⟨N,fun n hn => ?_⟩
  have hle : (N : Rat) ≤ n := Rat.natCast_le_natCast.mpr hn
  have hnn : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have hpos : 0 < (n : Rat)+1 := by grind
  have hlt : 1/epsilon < (n : Rat)+1 := by grind
  have hm := Rat.mul_lt_mul_of_pos_right hlt he
  have hcan : (1/epsilon)*epsilon=1 := by grind
  rw [hcan] at hm
  apply (Rat.div_lt_iff hpos).mpr
  grind

/-- Dense approximants of a class-Cauchy sequence are themselves Cauchy. -/
theorem approximants_cauchy (f : Nat → CompletedScalar) (a : Seq)
    (hf : ClassCauchy f) (ha : ∀ n, Close (embed (a n)) (f n) (radius n)) : Cauchy a := by
  intro epsilon he
  have hd : 0 < epsilon/1000 := by grind
  obtain ⟨N,hN⟩ := hf (epsilon/1000) hd
  obtain ⟨M,hM⟩ := radius_small (epsilon/1000) hd
  refine ⟨N+M,fun m n hm hn => ?_⟩
  have hleft := close_mono (ha m) (Rat.le_of_lt (hM m (by omega)))
  have hright := close_symm (close_mono (ha n) (Rat.le_of_lt (hM n (by omega))))
  have hmiddle := hN m n (by omega) (by omega)
  have hchain := close_chain_three hd hleft hmiddle hright
  have ht := close_constants_bound (show 0 < 81*(epsilon/1000) by grind) hchain
  grind

/-- The class of the approximating sequence is the limit of the input classes. -/
theorem approximants_converge (f : Nat → CompletedScalar) (a : Sequence)
    (ha : ∀ n, Close (embed (a.values n)) (f n) (radius n)) :
    Converges f (ofSequence a) := by
  intro epsilon he
  have hd : 0 < epsilon/10 := by grind
  obtain ⟨N,hN⟩ := radius_small (epsilon/10) hd
  obtain ⟨M,hM⟩ := representative_converges a (epsilon/10) hd
  refine ⟨N+M,fun n hn => ?_⟩
  have hleft := close_symm (close_mono (ha n) (Rat.le_of_lt (hN n (by omega))))
  have hright := hM n (by omega)
  exact close_mono (close_triangle hd hleft hright) (by grind)

/-- Every Cauchy sequence of actual scalar classes has an actual scalar-class limit. -/
theorem complete (f : Nat → CompletedScalar) (hf : ClassCauchy f) :
    ∃ x : CompletedScalar, Converges f x := by
  classical
  let a : Seq := fun n => Classical.choose (embedding_dense (f n) (radius n) (radius_positive n))
  have ha : ∀ n, Close (embed (a n)) (f n) (radius n) := fun n =>
    Classical.choose_spec (embedding_dense (f n) (radius n) (radius_positive n))
  let s : Sequence := ⟨a,approximants_cauchy f a hf ha⟩
  exact ⟨ofSequence s,approximants_converge f s ha⟩

theorem complete_unique (f : Nat → CompletedScalar) (hf : ClassCauchy f) :
    ∃ x : CompletedScalar, Converges f x ∧ ∀ y, Converges f y → y=x := by
  obtain ⟨x,hx⟩ := complete f hf
  exact ⟨x,hx,fun _ hy => limit_unique hy hx⟩

theorem converges_cauchy {f : Nat → CompletedScalar} {x : CompletedScalar}
    (h : Converges f x) : ClassCauchy f := by
  intro epsilon he
  have hd : 0 < epsilon/10 := by grind
  obtain ⟨N,hN⟩ := h (epsilon/10) hd
  refine ⟨N,fun m n hm hn => ?_⟩
  exact close_mono (close_triangle hd (hN m hm) (close_symm (hN n hn))) (by grind)

/-- The induced class notion agrees with the original rational-sequence notion. -/
theorem embedded_cauchy_iff (a : Seq) : ClassCauchy (fun n => embed (a n)) ↔ Cauchy a := by
  constructor
  · intro h epsilon he
    have hd : 0 < epsilon/10 := by grind
    obtain ⟨N,hN⟩ := h (epsilon/10) hd
    refine ⟨N,fun m n hm hn => ?_⟩
    have ht := close_constants_bound hd (hN m n hm hn)
    grind
  · intro h epsilon he
    obtain ⟨N,hN⟩ := h epsilon he
    refine ⟨N,fun m n hm hn => ?_⟩
    exact ⟨sequenceConstant (a m),sequenceConstant (a n),rfl,rfl,0,fun _ _ => hN m n hm hn⟩

end Concise.NativeCauchyScalarCompleteness
