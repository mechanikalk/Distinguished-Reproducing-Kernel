import Drk.Papers.DistinguishedReproducingKernel.SectionExtensionCovariance
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Check covariance on a full three-coordinate RKHS for noncommuting label
permutations. The second action is calculated by conjugation, not supplied as
an independent Hilbert operator. A second check retains a nontrivial line phase.
These are checks of the extension layer, not full DRK realizations.
-/

noncomputable section
open scoped InnerProductSpace
open Drk.DRK.KernelSectionExtension Drk.DRK.SectionExtensionCovariance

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
private def original := Equiv.swap (1 : Fin 3) 2
private def recomputed (x : Fin 3) := exchange (original (exchange.symm x))

private theorem recomputed_conjugacy (x : Fin 3) :
    recomputed (exchange x) = exchange (original x) := by
  simp [recomputed]

-- Noncommuting label actions: the transported return really changes.
example : recomputed (0 : Fin 3) = 2 ∧ original (0 : Fin 3) = 0 := by
  decide

-- Covariance is now an equality on arbitrary full RKHS content.
example (a : Three) :
    operator (fun x => RKHS.kerFun Three (recomputed x) 1)
        (operator (fun x => RKHS.kerFun Three (exchange x) 1) a) =
      operator (fun x => RKHS.kerFun Three (exchange x) 1)
        (operator (fun x => RKHS.kerFun Three (original x) 1) a) := by
  exact geometric_operator_covariant exchange exchange.surjective (permutation_kernel exchange)
    original recomputed (permutation_kernel original) recomputed_conjugacy a

-- A common section-line phase is retained in the conjugating unitary.
private theorem phase_permutation_kernel (e : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    Complex.I * star Complex.I * RKHS.kernel Three (e i) (e j) 1 =
      RKHS.kernel Three i j 1 := by
  simp [permutation_kernel]

example (a : Three) :
    operator (weightedImages recomputed (fun _ => 1))
        (weightedUnitary exchange (fun _ => Complex.I) exchange.surjective
          (by simp) (phase_permutation_kernel exchange) a) =
      weightedUnitary exchange (fun _ => Complex.I) exchange.surjective
        (by simp) (phase_permutation_kernel exchange)
        (operator (weightedImages original (fun _ => 1)) a) := by
  exact weighted_geometric_covariant exchange exchange.surjective
    (fun _ => Complex.I) (by simp) (phase_permutation_kernel exchange)
    original recomputed (fun _ => 1) (fun _ => 1)
    (by simpa using permutation_kernel original) recomputed_conjugacy (by simp) a

#print axioms gram_of_transported_images
#print axioms operator_comp_covariant
#print axioms operator_covariant
#print axioms weighted_geometric_covariant
#print axioms geometric_covariant
#print axioms geometric_operator_covariant
