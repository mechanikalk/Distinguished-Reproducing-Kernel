import Drk.Papers.DistinguishedReproducingKernel.KernelAutomorphismPresentationLimits
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Check transported norm limits on a three-label RKHS. Scalar coefficients may
vary along any convergent sequence and are not normalized or fixed. The
permutation actions are nontrivial and their composition order is checked.
These are RKHS presentation-layer checks, not a full reproductive candidate.
-/

noncomputable section
open Filter Topology
open scoped InnerProductSpace
open Drk.DRK.KernelAutomorphismLift Drk.DRK.KernelAutomorphismPresentationLimits

private abbrev Three := EuclideanSpace ℂ (Fin 3)

private instance : RKHS ℂ Three (Fin 3) ℂ where
  coeCLM := ContinuousLinearMap.pi (fun i => PiLp.proj 2 _ i)
  coeCLM_injective := by
    intro x y h
    exact PiLp.ext (fun i => congrFun h i)

private theorem section_single (i : Fin 3) :
    RKHS.kerFun Three i 1 = EuclideanSpace.single i 1 := by
  apply ext_inner_right ℂ
  intro f
  rw [RKHS.kerFun_inner, EuclideanSpace.inner_single_left]
  change ⟪(1 : ℂ), f.ofLp i⟫_ℂ = star (1 : ℂ) * f.ofLp i
  simp

private theorem kernel_delta (i j : Fin 3) :
    RKHS.kernel Three i j 1 = if i = j then 1 else 0 := by
  rw [← RKHS.kerFun_apply, section_single]
  change (EuclideanSpace.single j (1 : ℂ) : Three).ofLp i = _
  simp [EuclideanSpace.single, PiLp.single_apply]

private theorem permutation_kernel (e : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    RKHS.kernel Three (e i) (e j) 1 = RKHS.kernel Three i j 1 := by
  simp only [kernel_delta, e.injective.eq_iff]

private def exchange := Equiv.swap (0 : Fin 3) 1
private def second := Equiv.swap (1 : Fin 3) 2

private theorem one_label_tendsto (x : Fin 3) (a : ℕ → ℂ) (a₀ : ℂ)
    (ha : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun j => Finsupp.linearCombination ℂ
      (fun w => RKHS.kerFun Three w 1) (Finsupp.single x (a j))) atTop
      (𝓝 (a₀ • RKHS.kerFun Three x 1)) := by
  simpa only [Finsupp.linearCombination_single] using ha.smul_const (RKHS.kerFun Three x 1)

-- The coefficient is retained at every stage and in the transported limit.
example (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun j => a j • RKHS.kerFun Three 1 1) atTop
      (𝓝 (a₀ • RKHS.kerFun Three 1 1)) := by
  have h := transported_expansions_tendsto exchange (permutation_kernel exchange)
    atTop (fun j => Finsupp.single 0 (a j)) (a₀ • RKHS.kerFun Three 0 1)
    (one_label_tendsto 0 a a₀ ha)
  simpa [Finsupp.linearCombination_single, map_smul, lift_section, exchange] using h

-- A separately obtained limit of those same stages must be the transported
-- section, without identifying it with an unrelated input-group operator.
example (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (g : Three)
    (hg : Tendsto (fun j => a j • RKHS.kerFun Three 1 1) atTop (𝓝 g)) :
    g = a₀ • RKHS.kerFun Three 1 1 := by
  have h := transported_limit_eq exchange (permutation_kernel exchange)
    atTop (fun j => Finsupp.single 0 (a j)) (a₀ • RKHS.kerFun Three 0 1) g
    (one_label_tendsto 0 a a₀ ha) (by simpa [exchange] using hg)
  simpa [map_smul, lift_section, exchange] using h

-- Scalar point evaluation reads the inverse-pullback coordinate at the limit.
example (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun j => (Finsupp.linearCombination ℂ
      (fun w => RKHS.kerFun Three (exchange w) 1) (Finsupp.single 0 (a j))) (1 : Fin 3))
      atTop (𝓝 ((a₀ • RKHS.kerFun Three 0 1) (exchange.symm (1 : Fin 3)))) := by
  exact transported_evaluation_tendsto exchange (permutation_kernel exchange)
    atTop (fun j => Finsupp.single 0 (a j)) (a₀ • RKHS.kerFun Three 0 1)
    (one_label_tendsto 0 a a₀ ha) (1 : Fin 3)

-- Composition order matters for these two kernel automorphisms.
example : exchange (second (2 : Fin 3)) = 0 ∧ second (exchange (2 : Fin 3)) = 1 := by
  decide

example (c : ℕ → Fin 3 →₀ ℂ) (f : Three)
    (hf : Tendsto (fun j => Finsupp.linearCombination ℂ
      (fun x => RKHS.kerFun Three x 1) (c j)) atTop (𝓝 f)) :
    Tendsto (fun j => Finsupp.linearCombination ℂ
      (fun x => RKHS.kerFun Three (exchange (second x)) 1) (c j)) atTop
      (𝓝 (lift exchange (permutation_kernel exchange)
        (lift second (permutation_kernel second) f))) :=
  composed_expansions_tendsto exchange second (permutation_kernel exchange)
    (permutation_kernel second) atTop c f hf

#print axioms transported_expansions_tendsto
#print axioms transported_limit_eq
#print axioms composed_expansions_tendsto
#print axioms marker_pair_tendsto
#print axioms transported_evaluation_tendsto
