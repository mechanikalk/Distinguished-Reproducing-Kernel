import Drk.Papers.NoFreeParameters.OctonionicLeftReturnConstruction

noncomputable section
open Drk.FPL
open OctonionicBoundaryObstruction OctonionicCubicEndpoint OctonionicRelativePrimitive
open OctonionicLeftReturnConstruction

-- The exact full-valued readout needs source labels inside the ball only;
-- no independently supplied metric or bracket identity is assumed.
example (Q : Horizontal →ₗ[ℝ] Horizontal)
    (hreturn : ∀ p q, normSq p < 1 → normSq q < 1 → kernel (Q p) (Q q) = kernel p q)
    (p q : Horizontal) : octMul (octConj (Q q)) (Q p) = octMul (octConj q) p :=
  ordered_pair_of_local_kernel_return Q hreturn p q

example (z : Vertical) :
    ¬ (∀ p q, normSq p < 1 → normSq q < 1 →
      kernel (leftGenerator z p) (leftGenerator z q) = kernel p q) :=
  no_exact_left_generator_return_on_interior z

-- Positive metric and quadratic controls: a concrete unit generator has both
-- properties, although the literal full kernel still fails exact return.
example (x : Horizontal) :
    normSq (leftGenerator ![1, 0, 0, 0, 0, 0, 0] x) = normSq x := by
  dsimp [leftGenerator, octMul, normSq, cross, gram]
  simp [Fin.sum_univ_succ]
  ring

example (x : Horizontal) :
    leftGenerator ![1, 0, 0, 0, 0, 0, 0]
      (leftGenerator ![1, 0, 0, 0, 0, 0, 0] x) = -x := by
  rw [leftGenerator_sq]
  norm_num [gram, Fin.sum_univ_succ]

-- The same derivative-defined response, without an independent identification
-- premise, cannot return the endpoint kernel either.
example (z : Vertical) (hz : gram z z = 1) (a : ℝ)
    (hreturn : ∀ p q,
      kernel (deriv (fun t => relative z a t p) 0)
        (deriv (fun t => relative z a t q) 0) = kernel p q) : False := by
  apply no_exact_left_generator_return z
  intro p q
  simpa only [(relative_hasDerivAt z hz a p).deriv,
    (relative_hasDerivAt z hz a q).deriv] using hreturn p q

-- This rules out all-parameter exactness, not each individual phase. The
-- identity phase really does return the full kernel for arbitrary z.
example (z : Vertical) (p q : Horizontal) :
    kernel (phaseAction z 0 p) (phaseAction z 0 q) = kernel p q := by
  simp [phaseAction_eq]

example (z : Vertical) :
    ¬ (∀ t : ℝ, ∀ p q, kernel (phaseAction z t p) (phaseAction z t q) = kernel p q) :=
  no_exact_phase_family_return z

-- The actual output uses this input's internal kernel and coefficient; no
-- kernel invariance property or frozen external direction is put in the state.
example {S : Type*}
    (ki : S → Horizontal → Horizontal → Horizontal) (extra : S → Prop)
    (z : S → Vertical) (next : S → S) (s : S) :
    (proposal ki extra z next).action s =
      some ((fun p q => ki s (leftGenerator (z s) p) (leftGenerator (z s) q)), next s) := rfl

example {S : Type*}
    (ki : S → Horizontal → Horizontal → Horizontal) (extra : S → Prop)
    (z : S → Vertical) (next : S → S)
    (D : (proposal ki extra z next).AdmittedDomain) (s t : S) : ¬ D.Transition s t :=
  no_transition ki extra z next D s t

example {S : Type*}
    (ki : S → Horizontal → Horizontal → Horizontal) (extra : S → Prop)
    (z : S → Vertical) (next : S → S)
    (D : (proposal ki extra z next).AdmittedDomain) : ¬ D.ReproductiveBranch :=
  no_branch ki extra z next D

-- The admitted-domain predecessor clause excludes even an admitted state;
-- an empty domain does not provide a nonempty branch.
example {S : Type*}
    (ki : S → Horizontal → Horizontal → Horizontal) (extra : S → Prop)
    (z : S → Vertical) (next : S → S)
    (D : (proposal ki extra z next).AdmittedDomain) (s : S) : ¬ D.admitted s := by
  intro hs
  obtain ⟨p, hp, hout⟩ := D.prior hs
  exact no_transition ki extra z next D p s ⟨hp, hout, hs⟩

#print axioms ordered_pair_of_local_kernel_return
#print axioms no_exact_left_generator_return_on_interior
#print axioms no_exact_left_generator_return
#print axioms no_exact_quarter_phase_return
#print axioms no_exact_phase_family_return
#print axioms no_transition
#print axioms no_branch
