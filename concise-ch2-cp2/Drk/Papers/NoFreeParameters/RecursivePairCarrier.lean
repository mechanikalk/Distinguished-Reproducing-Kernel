import Drk.Papers.NoFreeParameters.JointDualResponse
import Drk.Papers.NoFreeParameters.CayleyPairReturn

/-!
The same carried pair under finite words of exact two-term rotations.
Every transported pair generates the original tangent span, and the anchor
plus arbitrary finite response histories generates exactly its homogeneous
carrier. Span containment is proved from the actual update formulas, rather
than imposed as a condition on history contents.

The final identities identify these updates with the existing matrix Cayley
return on a pair satisfying Q u = -v and Q v = u. The carrier statements
concern tangent labels and their anchor-displacement responses, not the whole
section state or an arbitrary admitted ambient carrier.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.RecursivePairCarrier

open JointDualResponse CayleyPairReturn PolynomialReturnAudit

/-- Exact real two-term coefficients on the active pair. -/
-- Review role: SUPPORT | RecursivePairCarrier.Coefficients
structure Coefficients where
  a : ℝ
  b : ℝ
  circle : a ^ 2 + b ^ 2 = 1

/-- Cayley coordinates supply the coefficients, including the quarter return. -/
-- Review role: SUPPORT | RecursivePairCarrier.cayleyCoefficients
def cayleyCoefficients (t : ℝ) : Coefficients where
  a := cayleyA t
  b := cayleyB t
  circle := by
    unfold cayleyA cayleyB
    have h : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [h]
    ring

section PairAlgebra
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Both members of the current pair are transported by the same rotation. -/
-- Review role: SUPPORT | RecursivePairCarrier.pairStep
def pairStep (c : Coefficients) (p : E × E) : E × E :=
  ((c.a : ℂ) • p.1 - (c.b : ℂ) • p.2,
    (c.b : ℂ) • p.1 + (c.a : ℂ) • p.2)

/-- Opposite mixing is the inverse at the same carried pair. -/
-- Review role: SUPPORT | RecursivePairCarrier.inverseCoefficients
def inverseCoefficients (c : Coefficients) : Coefficients :=
  ⟨c.a, -c.b, by simpa using c.circle⟩

/-- The computed pair update has an exact predecessor. -/
-- Review role: BRIDGE | RecursivePairCarrier.pairStep_inverse
theorem pairStep_inverse (c : Coefficients) (p : E × E) :
    pairStep (inverseCoefficients c) (pairStep c p) = p := by
  have h : (c.a : ℂ) ^ 2 + (c.b : ℂ) ^ 2 = 1 := by exact_mod_cast c.circle
  apply Prod.ext
  · change (c.a : ℂ) • ((c.a : ℂ) • p.1 - (c.b : ℂ) • p.2) -
      ((-c.b : ℝ) : ℂ) • ((c.b : ℂ) • p.1 + (c.a : ℂ) • p.2) = p.1
    push_cast
    calc
      _ = ((c.a : ℂ) ^ 2 + (c.b : ℂ) ^ 2) • p.1 := by module
      _ = p.1 := by rw [h, one_smul]
  · change ((-c.b : ℝ) : ℂ) • ((c.a : ℂ) • p.1 - (c.b : ℂ) • p.2) +
      (c.a : ℂ) • ((c.b : ℂ) • p.1 + (c.a : ℂ) • p.2) = p.2
    push_cast
    calc
      _ = ((c.a : ℂ) ^ 2 + (c.b : ℂ) ^ 2) • p.2 := by module
      _ = p.2 := by rw [h, one_smul]

/-- A finite word re-evaluates the same two-vector update at every stage. -/
-- Review role: SUPPORT | RecursivePairCarrier.wordPair
def wordPair : List Coefficients → E × E → E × E
  | [], p => p
  | c :: cs, p => pairStep c (wordPair cs p)

private theorem pairStep_span_le (c : Coefficients) (u v : E) :
    Submodule.span ℂ {(pairStep c (u, v)).1, (pairStep c (u, v)).2} ≤
      Submodule.span ℂ {u, v} := by
  apply Submodule.span_le.mpr
  intro x hx
  have hu : u ∈ Submodule.span ℂ {u, v} := Submodule.subset_span (by simp)
  have hv : v ∈ Submodule.span ℂ {u, v} := Submodule.subset_span (by simp)
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact (Submodule.span ℂ {u, v}).sub_mem ((Submodule.span ℂ {u, v}).smul_mem _ hu)
      ((Submodule.span ℂ {u, v}).smul_mem _ hv)
  · have he : x = (pairStep c (u, v)).2 := Set.mem_singleton_iff.mp hx
    rw [he]
    exact (Submodule.span ℂ {u, v}).add_mem ((Submodule.span ℂ {u, v}).smul_mem _ hu)
      ((Submodule.span ℂ {u, v}).smul_mem _ hv)

/-- The actual update formulas retain the entire original span in both directions. -/
-- Review role: BRIDGE | RecursivePairCarrier.pairStep_span
theorem pairStep_span (c : Coefficients) (u v : E) :
    Submodule.span ℂ {(pairStep c (u, v)).1, (pairStep c (u, v)).2} =
      Submodule.span ℂ {u, v} := by
  apply le_antisymm (pairStep_span_le c u v)
  have h := pairStep_span_le (inverseCoefficients c)
    (pairStep c (u, v)).1 (pairStep c (u, v)).2
  simpa only [Prod.eta, pairStep_inverse] using h

/-- Arbitrarily long words, with independently varying coefficients, create no
new tangent direction and lose none of the original pair span. -/
-- Review role: BRIDGE | RecursivePairCarrier.wordPair_span
theorem wordPair_span (cs : List Coefficients) (u v : E) :
    Submodule.span ℂ {(wordPair cs (u, v)).1, (wordPair cs (u, v)).2} =
      Submodule.span ℂ {u, v} := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change Submodule.span ℂ {(pairStep c (wordPair cs (u, v))).1,
      (pairStep c (wordPair cs (u, v))).2} = _
    rw [← Prod.eta (wordPair cs (u, v)), pairStep_span, ih]

end PairAlgebra

section GeneratedCarrier
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

-- Review role: BRIDGE | RecursivePairCarrier.pairStep_activeSpace
theorem pairStep_activeSpace (c : Coefficients) (u v : E) :
    activeSpace (pairStep c (u, v)).1 (pairStep c (u, v)).2 = activeSpace u v :=
  pairStep_span c u v

-- Review role: BRIDGE | RecursivePairCarrier.wordPair_activeSpace
theorem wordPair_activeSpace (cs : List Coefficients) (u v : E) :
    activeSpace (wordPair cs (u, v)).1 (wordPair cs (u, v)).2 = activeSpace u v :=
  wordPair_span cs u v

/-- The anchor is retained along with the recursively regenerated tangent span. -/
-- Review role: BRIDGE | RecursivePairCarrier.wordPair_activeCarrier
theorem wordPair_activeCarrier (cs : List Coefficients) (u v : E) :
    activeCarrier (wordPair cs (u, v)).1 (wordPair cs (u, v)).2 =
      activeCarrier u v := by
  unfold activeCarrier
  rw [wordPair_activeSpace]

/-- Finite response histories start from the anchor. At every event either
member of any transported frame can act, on either dual branch. -/
-- Review role: SUPPORT | RecursivePairCarrier.Generated
inductive Generated (u v : E) : E × ℂ → Prop
  | anchor : Generated u v (0, 1)
  | first (cs : List Coefficients) {x : E × ℂ} (hx : Generated u v x) :
      Generated u v (response (wordPair cs (u, v)).1 x)
  | second (cs : List Coefficients) {x : E × ℂ} (hx : Generated u v x) :
      Generated u v (response (wordPair cs (u, v)).2 x)
  | compactFirst (cs : List Coefficients) {x : E × ℂ} (hx : Generated u v x) :
      Generated u v (compactResponse (wordPair cs (u, v)).1 x)
  | compactSecond (cs : List Coefficients) {x : E × ℂ} (hx : Generated u v x) :
      Generated u v (compactResponse (wordPair cs (u, v)).2 x)

/-- Complex linear content generated by all these actual finite histories. -/
-- Review role: SUPPORT | RecursivePairCarrier.generatedCarrier
def generatedCarrier (u v : E) : Submodule ℂ (E × ℂ) :=
  Submodule.span ℂ {x | Generated u v x}

/-- Every generated history is confined by the calculated response and frame
transport, without a membership assumption on the history output. -/
-- Review role: BRIDGE | RecursivePairCarrier.generated_mem_activeCarrier
theorem generated_mem_activeCarrier (u v : E) {x : E × ℂ}
    (hx : Generated u v x) : x ∈ activeCarrier u v := by
  induction hx with
  | anchor => exact anchor_mem_activeCarrier u v
  | first cs hx ih =>
    rw [← wordPair_activeCarrier cs u v]
    exact (responses_mem_activeCarrier _ _ _).1
  | second cs hx ih =>
    rw [← wordPair_activeCarrier cs u v]
    exact (responses_mem_activeCarrier _ _ _).2.1
  | compactFirst cs hx ih =>
    rw [← wordPair_activeCarrier cs u v]
    exact (responses_mem_activeCarrier _ _ _).2.2.1
  | compactSecond cs hx ih =>
    rw [← wordPair_activeCarrier cs u v]
    exact (responses_mem_activeCarrier _ _ _).2.2.2

/-- Equality follows from generated histories: the two initial anchor
responses supply the reverse inclusion, so no ambient totality is assumed. -/
-- Review role: MAIN | RecursivePairCarrier.generatedCarrier_eq_activeCarrier
theorem generatedCarrier_eq_activeCarrier (u v : E) :
    generatedCarrier u v = activeCarrier u v := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (fun _ hx => generated_mem_activeCarrier u v hx)
  · have ha : (0, (1 : ℂ)) ∈ generatedCarrier u v :=
      Submodule.subset_span Generated.anchor
    have hu : (u, (0 : ℂ)) ∈ generatedCarrier u v := by
      have h := Submodule.subset_span (R := ℂ)
        (s := {x | Generated u v x}) (Generated.first [] Generated.anchor)
      simpa [response, wordPair] using h
    have hv : (v, (0 : ℂ)) ∈ generatedCarrier u v := by
      have h := Submodule.subset_span (R := ℂ)
        (s := {x | Generated u v x}) (Generated.second [] Generated.anchor)
      simpa [response, wordPair] using h
    rintro ⟨w, a⟩ ⟨hw, _⟩
    obtain ⟨b, c, rfl⟩ := Submodule.mem_span_pair.mp hw
    simpa using (generatedCarrier u v).add_mem
      ((generatedCarrier u v).add_mem ((generatedCarrier u v).smul_mem b hu)
        ((generatedCarrier u v).smul_mem c hv)) ((generatedCarrier u v).smul_mem a ha)

/-- The recursive generated carrier is the least common invariant submodule
containing the anchor. This is a property proved of the history construction. -/
-- Review role: BRIDGE | RecursivePairCarrier.generatedCarrier_minimal
theorem generatedCarrier_minimal (u v : E) (S : Submodule ℂ (E × ℂ))
    (hanchor : (0, (1 : ℂ)) ∈ S)
    (hU : ∀ x ∈ S, response u x ∈ S)
    (hV : ∀ x ∈ S, response v x ∈ S) : generatedCarrier u v ≤ S := by
  rw [generatedCarrier_eq_activeCarrier]
  exact activeCarrier_minimal u v S hanchor hU hV

/-- An orthonormal carried pair gives a three-dimensional generated homogeneous
carrier, even when the unused ambient tangent space is infinite-dimensional. -/
-- Review role: MAIN | RecursivePairCarrier.generatedCarrier_finrank
theorem generatedCarrier_finrank (u v : E) (hon : Orthonormal ℂ ![u, v]) :
    Module.finrank ℂ (generatedCarrier u v) = 3 := by
  rw [generatedCarrier_eq_activeCarrier]
  exact activeCarrier_finrank u v hon

/-- Limits of generated histories remain in the same generated carrier;
completion therefore adds no ambient tangent direction. -/
-- Review role: BRIDGE | RecursivePairCarrier.generated_limit_mem
theorem generated_limit_mem (u v : E) (hon : Orthonormal ℂ ![u, v])
    (f : ℕ → E × ℂ) (hf : ∀ k, Generated u v (f k)) (x : E × ℂ)
    (hlim : Filter.Tendsto f Filter.atTop (nhds x)) : x ∈ generatedCarrier u v := by
  letI : FiniteDimensional ℂ (generatedCarrier u v) :=
    Module.finite_of_finrank_pos (by rw [generatedCarrier_finrank u v hon]; norm_num)
  exact (generatedCarrier u v).closed_of_finiteDimensional.mem_of_tendsto hlim
    (Filter.Eventually.of_forall (fun k => Submodule.subset_span (hf k)))

end GeneratedCarrier

section MatrixBridge
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Re-evaluating the full trace-corrected generator from the transported pair
returns the same generator. This is calculated before any ambient restriction. -/
-- Review role: BRIDGE | RecursivePairCarrier.pairStep_regenerates_generator
theorem pairStep_regenerates_generator (c : Coefficients) (u v : n → ℂ) :
    CommutatorSelection.tangentGenerator (pairStep c (u, v)).1 (pairStep c (u, v)).2 =
      CommutatorSelection.tangentGenerator u v := by
  have h : (c.a : ℂ) ^ 2 + (c.b : ℂ) ^ 2 = 1 := by exact_mod_cast c.circle
  have hblock : CommutatorSelection.pairBlock
      (pairStep c (u, v)).1 (pairStep c (u, v)).2 =
      CommutatorSelection.pairBlock u v := by
    ext i j
    simp only [CommutatorSelection.pairBlock, pairStep, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_sub,
      star_mul, Complex.star_def, Complex.conj_ofReal]
    calc
      _ = ((c.a : ℂ) ^ 2 + (c.b : ℂ) ^ 2) *
          (u i * star (v j) - v i * star (u j)) := by
        simp only [Complex.star_def]
        ring
      _ = _ := by rw [h, one_mul]; rfl
  simp only [CommutatorSelection.tangentGenerator, hblock]

/-- Every finite re-evaluation regenerates the same full pair generator. -/
-- Review role: BRIDGE | RecursivePairCarrier.wordPair_regenerates_generator
theorem wordPair_regenerates_generator (cs : List Coefficients) (u v : n → ℂ) :
    CommutatorSelection.tangentGenerator (wordPair cs (u, v)).1 (wordPair cs (u, v)).2 =
      CommutatorSelection.tangentGenerator u v := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change CommutatorSelection.tangentGenerator (pairStep c (wordPair cs (u, v))).1
      (pairStep c (wordPair cs (u, v))).2 = _
    rw [← Prod.eta (wordPair cs (u, v)), pairStep_regenerates_generator, ih]

/-- The same two-term matrix return has precisely the computed pair update
whenever its generator is the carried quarter action on that pair. -/
-- Review role: BRIDGE | RecursivePairCarrier.twoTerm_pairStep
theorem twoTerm_pairStep (Q : Matrix n n ℂ) (u v : n → ℂ)
    (hQu : Q.mulVec u = -v) (hQv : Q.mulVec v = u) (c : Coefficients) :
    ((BackwardReturnSelection.twoTerm Q c.a c.b).mulVec u,
      (BackwardReturnSelection.twoTerm Q c.a c.b).mulVec v) = pairStep c (u, v) := by
  simp [BackwardReturnSelection.twoTerm, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, hQu, hQv, pairStep, sub_eq_add_neg, add_comm]

/-- The existing polynomial Cayley matrix acts by the same computed rotation
on its carried pair. No statement that the pair spans the ambient is used. -/
-- Review role: BRIDGE | RecursivePairCarrier.cayley_pairStep
theorem cayley_pairStep (Q : Matrix n n ℂ) (u v : n → ℂ)
    (hQu : Q.mulVec u = -v) (hQv : Q.mulVec v = u) (t : ℝ) :
    ((cayleyReturn Q t).mulVec u, (cayleyReturn Q t).mulVec v) =
      pairStep (cayleyCoefficients t) (u, v) := by
  have hQuu : (Q * Q).mulVec u = -u := by
    rw [← Matrix.mulVec_mulVec, hQu, Matrix.mulVec_neg, hQv]
  have hQvv : (Q * Q).mulVec v = -v := by
    rw [← Matrix.mulVec_mulVec, hQv, hQu]
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have ha : 1 - 2 * t ^ 2 / (1 + t ^ 2) = cayleyA t := by
    unfold cayleyA
    field_simp [hden]
    ring
  have haC : (1 : ℂ) - ((2 * t ^ 2 / (1 + t ^ 2) : ℝ) : ℂ) =
      (cayleyA t : ℂ) := by exact_mod_cast ha
  apply Prod.ext <;>
    simp only [cayleyReturn, polynomialReturn, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, hQu, hQv, hQuu, hQvv,
      pairStep, cayleyCoefficients, cayleyB]
  · rw [← haC]
    module
  · rw [← haC]
    module

/-- Actual Cayley transport leaves the carried pair's generated span unchanged
in every finite ambient dimension, including one with an inactive complement. -/
-- Review role: BRIDGE | RecursivePairCarrier.cayley_pair_span
theorem cayley_pair_span (Q : Matrix n n ℂ) (u v : n → ℂ)
    (hQu : Q.mulVec u = -v) (hQv : Q.mulVec v = u) (t : ℝ) :
    Submodule.span ℂ {(cayleyReturn Q t).mulVec u, (cayleyReturn Q t).mulVec v} =
      Submodule.span ℂ {u, v} := by
  have h := cayley_pairStep Q u v hQu hQv t
  have hfirst := congrArg Prod.fst h
  have hsecond := congrArg Prod.snd h
  dsimp only at hfirst hsecond
  rw [hfirst, hsecond]
  exact pairStep_span _ u v

end MatrixBridge

section CarriedCompanion
open CarriedAnchorFrame CommutatorSelection GlobalReturnSuccessor

private theorem companion_real_linear (δ : ℂ) (u v : Fin 2 → ℂ) (a b : ℝ) :
    companion δ ((a : ℂ) • u + (b : ℂ) • v) =
      (a : ℂ) • companion δ u + (b : ℂ) • companion δ v := by
  ext i
  fin_cases i <;> simp [companion] <;> ring

private theorem companion_twice {δ : ℂ} (hδ : ‖δ‖ = 1) (u : Fin 2 → ℂ) :
    companion δ (companion δ u) = -u := by
  have hn : Complex.normSq δ = 1 := by rw [Complex.normSq_eq_norm_sq, hδ]; norm_num
  have hd : δ * (starRingEnd ℂ) δ = 1 := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hn
    simpa [Complex.normSq_eq_conj_mul_self, mul_comm] using h
  ext i
  fin_cases i <;> simp [companion, ← mul_assoc, hd]

/-- Reconstructing the companion after transport gives exactly the second
transported vector, with the original carried determinant phase. -/
-- Review role: BRIDGE | RecursivePairCarrier.pairStep_regenerates_companion
theorem pairStep_regenerates_companion (c : Coefficients) (δ : ℂ)
    (hδ : ‖δ‖ = 1) (u : Fin 2 → ℂ) :
    companion δ (pairStep c (u, companion δ u)).1 =
      (pairStep c (u, companion δ u)).2 := by
  change companion δ ((c.a : ℂ) • u - (c.b : ℂ) • companion δ u) =
    (c.b : ℂ) • u + (c.a : ℂ) • companion δ u
  have h := companion_real_linear δ u (companion δ u) c.a (-c.b)
  rw [companion_twice hδ] at h
  simpa only [Complex.ofReal_neg, neg_smul, smul_neg, neg_neg,
    sub_eq_add_neg, add_comm] using h

private theorem normSq_unit_coefficient {u : Fin 2 → ℂ}
    (hu : ∑ i, Complex.normSq (u i) = 1) : ∑ i, star (u i) * u i = 1 := by
  have h := congrArg (fun r : ℝ => (r : ℂ)) hu
  simpa [Complex.normSq_eq_conj_mul_self, Complex.star_def] using h

/-- The original carried generator has the two required actions by its
calculated companion formula and seed normalization. -/
-- Review role: BRIDGE | RecursivePairCarrier.sharedReturn_pair_action
theorem sharedReturn_pair_action (δ : ℂ) (u : Fin 2 → ℂ)
    (hδ : ‖δ‖ = 1) (hu : ∑ i, Complex.normSq (u i) = 1) :
    (sharedReturn δ u).mulVec u = -companion δ u ∧
      (sharedReturn δ u).mulVec (companion δ u) = u := by
  have huv := companion_orthogonal δ u
  have hvu : ∑ i, star (companion δ u i) * u i = 0 := by
    have h := congrArg star huv
    simpa only [Fin.sum_univ_two, star_add, StarMul.star_mul,
      star_star, star_zero, mul_comm] using h
  constructor
  · rw [sharedReturn, tangentGenerator_eq_pairBlock, pairBlock_mulVec,
      normSq_unit_coefficient hu, hvu]
    simp
  · rw [sharedReturn, tangentGenerator_eq_pairBlock, pairBlock_mulVec,
      normSq_unit_coefficient (companion_normSq hδ hu), huv]
    simp

/-- The existing Cayley return and re-evaluated carried companion produce
exactly the same pair recurrence; no independent second vector is chosen. -/
-- Review role: MAIN | RecursivePairCarrier.carried_cayley_recurrence
theorem carried_cayley_recurrence (δ : ℂ) (u : Fin 2 → ℂ)
    (hδ : ‖δ‖ = 1) (hu : ∑ i, Complex.normSq (u i) = 1) (t : ℝ) :
    let u' := (cayleyReturn (sharedReturn δ u) t).mulVec u
    (u', companion δ u') = pairStep (cayleyCoefficients t) (u, companion δ u) := by
  obtain ⟨hQu, hQv⟩ := sharedReturn_pair_action δ u hδ hu
  have h := cayley_pairStep (sharedReturn δ u) u (companion δ u) hQu hQv t
  have hfirst := congrArg Prod.fst h
  dsimp only at hfirst
  apply Prod.ext
  · exact hfirst
  · change companion δ ((cayleyReturn (sharedReturn δ u) t).mulVec u) = _
    rw [hfirst, pairStep_regenerates_companion _ _ hδ]

end CarriedCompanion
end Drk.FPL.RecursivePairCarrier
