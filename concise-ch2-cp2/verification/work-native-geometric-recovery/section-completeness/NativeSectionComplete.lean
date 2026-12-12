import NativeSectionUniformity

/-! Completeness of the concrete quotient for its rational uniform structure.
For a Cauchy sequence of classes, choose finite kernel sections as approximants at
shrinking rational radii, prove these form an ordinary Cauchy sequence, and
use its actual quotient class as the limit. No completeness premise is used. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeSectionCompleteness
open NativeSectionCauchy
open NativeCauchyScalarCompleteness (radius radius_positive radius_small)

/-- Dense approximants of a class-Cauchy sequence are themselves Cauchy. -/
theorem approximants_cauchy (f : Nat → CompletedSection) (a : Seq)
    (hf : ClassCauchy f) (ha : ∀ n, Close (embed (a n)) (f n) (radius n)) : Cauchy a := by
  intro epsilon he
  have hd : 0 < epsilon/2000 := by grind
  obtain ⟨N,hN⟩ := hf (epsilon/2000) hd
  obtain ⟨M,hM⟩ := radius_small (epsilon/2000) hd
  refine ⟨N+M,fun m n hm hn => ?_⟩
  have hleft := close_mono (ha m) (Rat.le_of_lt (hM m (by omega)))
  have hright := close_symm (close_mono (ha n) (Rat.le_of_lt (hM n (by omega))))
  have hmiddle := hN m n (by omega) (by omega)
  have hchain := close_chain_three hd hleft hmiddle hright
  have ht := close_constants_bound (show 0 < 100*(epsilon/2000) by grind) hchain
  grind

/-- The class of the approximating sequence is the limit of the input classes. -/
theorem approximants_converge (f : Nat → CompletedSection) (a : Sequence)
    (ha : ∀ n, Close (embed (a.values n)) (f n) (radius n)) :
    Converges f (ofSequence a) := by
  intro epsilon he
  have hd : 0 < epsilon/12 := by grind
  obtain ⟨N,hN⟩ := radius_small (epsilon/12) hd
  obtain ⟨M,hM⟩ := representative_converges a (epsilon/12) hd
  refine ⟨N+M,fun n hn => ?_⟩
  have hleft := close_symm (close_mono (ha n) (Rat.le_of_lt (hN n (by omega))))
  have hright := hM n (by omega)
  exact close_mono (close_triangle hd hleft hright) (by grind)

/-- Every Cauchy sequence of section classes has a limit given by a class of finite sections. -/
theorem complete (f : Nat → CompletedSection) (hf : ClassCauchy f) :
    ∃ x : CompletedSection, Converges f x := by
  classical
  let a : Seq := fun n => Classical.choose (embedding_dense (f n) (radius n) (radius_positive n))
  have ha : ∀ n, Close (embed (a n)) (f n) (radius n) := fun n =>
    Classical.choose_spec (embedding_dense (f n) (radius n) (radius_positive n))
  let s : Sequence := ⟨a,approximants_cauchy f a hf ha⟩
  exact ⟨ofSequence s,approximants_converge f s ha⟩

theorem complete_unique (f : Nat → CompletedSection) (hf : ClassCauchy f) :
    ∃ x : CompletedSection, Converges f x ∧ ∀ y, Converges f y → y=x := by
  obtain ⟨x,hx⟩ := complete f hf
  exact ⟨x,hx,fun _ hy => limit_unique hy hx⟩

theorem converges_cauchy {f : Nat → CompletedSection} {x : CompletedSection}
    (h : Converges f x) : ClassCauchy f := by
  intro epsilon he
  have hd : 0 < epsilon/12 := by grind
  obtain ⟨N,hN⟩ := h (epsilon/12) hd
  refine ⟨N,fun m n hm hn => ?_⟩
  exact close_mono (close_triangle hd (hN m hm) (close_symm (hN n hn))) (by grind)

/-- The induced class notion agrees with the original energy-Cauchy condition on finite sections. -/
theorem embedded_cauchy_iff (a : Seq) : ClassCauchy (fun n => embed (a n)) ↔ Cauchy a := by
  constructor
  · intro h epsilon he
    have hd : 0 < epsilon/12 := by grind
    obtain ⟨N,hN⟩ := h (epsilon/12) hd
    refine ⟨N,fun m n hm hn => ?_⟩
    have ht := close_constants_bound hd (hN m n hm hn)
    grind
  · intro h epsilon he
    obtain ⟨N,hN⟩ := h epsilon he
    refine ⟨N,fun m n hm hn => ?_⟩
    exact ⟨sequenceConstant (a m),sequenceConstant (a n),rfl,rfl,0,fun _ _ => hN m n hm hn⟩

end Concise.NativeSectionCompleteness
