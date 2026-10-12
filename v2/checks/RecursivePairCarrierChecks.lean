import Drk.Papers.NoFreeParameters.RecursivePairCarrier

noncomputable section
open Drk.FPL.RecursivePairCarrier Drk.FPL.JointDualResponse

#print axioms pairStep_inverse
#print axioms pairStep_span
#print axioms wordPair_span
#print axioms pairStep_activeSpace
#print axioms wordPair_activeSpace
#print axioms wordPair_activeCarrier
#print axioms generated_mem_activeCarrier
#print axioms generatedCarrier_eq_activeCarrier
#print axioms generatedCarrier_minimal
#print axioms generatedCarrier_finrank
#print axioms generated_limit_mem
#print axioms pairStep_regenerates_generator
#print axioms wordPair_regenerates_generator
#print axioms twoTerm_pairStep
#print axioms cayley_pairStep
#print axioms cayley_pair_span
#print axioms pairStep_regenerates_companion
#print axioms sharedReturn_pair_action
#print axioms carried_cayley_recurrence

-- No finite-dimensional ambient or exhaustion premise is needed.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) (hon : Orthonormal ℂ ![u, v]) :
    generatedCarrier u v = activeCarrier u v ∧
      Module.finrank ℂ (generatedCarrier u v) = 3 :=
  ⟨generatedCarrier_eq_activeCarrier u v, generatedCarrier_finrank u v hon⟩

-- Mixed positive and negative Cayley steps preserve the same pair span.
example {E : Type*} [AddCommGroup E] [Module ℂ E] (u v : E) (s t : ℝ) :
    Submodule.span ℂ
      {(wordPair [cayleyCoefficients s, cayleyCoefficients (-t)] (u, v)).1,
       (wordPair [cayleyCoefficients s, cayleyCoefficients (-t)] (u, v)).2} =
      Submodule.span ℂ {u, v} := wordPair_span _ u v

-- Every finite response history, including one using different frames on
-- successive events, is an input to the same generated-carrier theorem.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) (cs ds : List Coefficients) :
    compactResponse (wordPair cs (u, v)).2
      (response (wordPair ds (u, v)).1 (0, 1)) ∈ generatedCarrier u v := by
  exact Submodule.subset_span
    (Generated.compactSecond cs (Generated.first ds Generated.anchor))

-- Matrix transport supplies the update formula before taking any span.
example {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℂ) (u v : n → ℂ)
    (hQu : Q.mulVec u = -v) (hQv : Q.mulVec v = u) (t : ℝ) :
    Submodule.span ℂ
      {(Drk.FPL.CayleyPairReturn.cayleyReturn Q t).mulVec u,
       (Drk.FPL.CayleyPairReturn.cayleyReturn Q t).mulVec v} =
      Submodule.span ℂ {u, v} := cayley_pair_span Q u v hQu hQv t
