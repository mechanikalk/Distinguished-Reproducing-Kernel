import Drk.Papers.NoFreeParameters.KernelPhaseConnection

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL KernelPhaseConnection KernelJetCarrier ActualKernelChernJet
open GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualBoundaryScalarReadout
open ActualKernelTriplePhase PhaseSectionCalculation RecursivePhaseWitness

private theorem seed_admitted (compact : Bool) :
    GluedAdmitted compact Unit (phaseSeed compact 1) :=
  phaseAxisCandidate_admitted compact Unit 1 (by norm_num) (fun _ => (1 / 2 : ℂ))

-- A real-valued positive feature kernel on a genuinely real base has no
-- imaginary directional connection coefficient. Positivity is not phase.
example (x v : ℝ) :
    coefficient (fun x y : ℝ => ((1 + x * y : ℝ) : ℂ)) x v = 0 := by
  have h : (fun t : ℝ => ((1 + x * (x + t • v) : ℝ) : ℂ)) =
      (fun t : ℝ => ((1 + (x + t • v) * x : ℝ) : ℂ)) := by
    funext t
    rw [mul_comm x]
  unfold coefficient
  rw [h, sub_self, zero_div]

-- Exact evaluation away from the half-radius marker exercises the full
-- compact chart formula supplied by differentiating the kernel itself.
example : coefficient (kernel true 3) (![1, 0] : Vec) ![Complex.I, 0] =
    -(3 / 2 : ℂ) * Complex.I := by
  rw [actual_coefficient_eq true _ _ (by norm_num [diagonalBase, Fin.sum_univ_two])]
  norm_num [unitaryConnection, diagonalBase, overlap, Fin.sum_univ_two]
  ring

-- The inverse-polynomial derivative is checked at a different interior
-- radius, retaining the actual noncompact denominator.
example : coefficient (kernel false 3) (![(1 / 3 : ℂ), 0] : Vec)
    ![Complex.I / 3, 0] = -(3 / 8 : ℂ) * Complex.I := by
  rw [actual_coefficient_eq false _ _ (by norm_num [diagonalBase, Fin.sum_univ_two,
    Complex.normSq_apply])]
  norm_num [unitaryConnection, diagonalBase, overlap, Fin.sum_univ_two,
    Complex.normSq_apply, map_ofNat]
  ring

-- Both actual branch values are supplied by the directional derivatives,
-- with no independent connection or nonzero-response hypothesis.
example :
    (coefficient (kernel true 3) (halfAnchor (phaseSeed true 1))
      (Complex.I • halfAnchor (phaseSeed true 1))).im = -3 / 5 ∧
    (coefficient (kernel false 3) (halfAnchor (phaseSeed false 1))
      (Complex.I • halfAnchor (phaseSeed false 1))).im = -1 :=
  ⟨actual_marker_coefficient (seed_admitted true),
    actual_marker_coefficient (seed_admitted false)⟩

-- The actual normalized triple identifies precisely that coefficient.
example (compact : Bool) :
    HasDerivAt (fun t => (Complex.log (actualTriple (phaseSeed compact 1) t)).im)
      (coefficient (kernel compact 3) (halfAnchor (phaseSeed compact 1))
        (Complex.I • halfAnchor (phaseSeed compact 1))).im 0 :=
  actual_triple_derivative (seed_admitted compact)

-- Generic real-base calculation with a nonzero supplied derivative: the
-- result uses no complex module structure on E.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : E → E → ℂ) (hK : ∀ x y, K x y = star (K y x)) (x v : E)
    (hdiag : K x x = 2)
    (hfirst : HasDerivAt (fun t : ℝ => K (x + t • v) x) (3 * Complex.I) 0) :
    coefficient K x v = -(3 / 2 : ℂ) * Complex.I := by
  convert coefficient_of_positive_hermitian K hK x v (3 * Complex.I)
    (show (0 : ℝ) < 2 by norm_num) (by simpa using hdiag) hfirst using 1
  norm_num

-- A pure endpoint phase can have a nonzero local coefficient while its
-- normalized triple is one. Thus nonzero coefficient alone is not a
-- gauge-independent curvature or phase supplier.
example :
    let K : ℝ → ℝ → ℂ := fun x y => Complex.exp (((x - y : ℝ) : ℂ) * Complex.I)
    coefficient K 0 1 = -Complex.I ∧ KernelTriplePhase.normalizedTriple K 0 1 2 = 1 := by
  dsimp only
  let K : ℝ → ℝ → ℂ := fun x y => Complex.exp (((x - y : ℝ) : ℂ) * Complex.I)
  change coefficient K 0 1 = -Complex.I ∧ KernelTriplePhase.normalizedTriple K 0 1 2 = 1
  have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun t : ℝ => K (0 + t • 1) 0) Complex.I 0 := by
    simpa [K] using (h0.mul_const Complex.I).cexp
  have h2 : HasDerivAt (fun t : ℝ => K 0 (0 + t • 1)) (-Complex.I) 0 := by
    simpa [K] using (h0.mul_const Complex.I).neg.cexp
  constructor
  · rw [coefficient_of_derivatives K 0 1 Complex.I (-Complex.I) h1 h2]
    norm_num [K]
    ring
  · norm_num [K, KernelTriplePhase.normalizedTriple, KernelTriplePhase.triple,
      ← Complex.exp_add]
    rw [show -Complex.I + -Complex.I + 2 * Complex.I = 0 by ring, Complex.exp_zero]

#print axioms coefficient_of_derivatives
#print axioms second_derivative_of_hermitian
#print axioms coefficient_of_positive_hermitian
#print axioms actual_slot_derivatives
#print axioms actual_coefficient_eq
#print axioms actual_marker_coefficient
#print axioms actual_triple_derivative
