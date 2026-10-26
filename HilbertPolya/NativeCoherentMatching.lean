import HilbertPolya.NativeReturnResolvent

/-!
All four native matching roots are realized by sections of the maintained
kernel, on both compact signs. The witnesses are finite combinations of the
four actual half-anchor markers. Their nonvanishing is checked by exact kernel
evaluation at the entering marker, without an assumed independent orbit.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace HilbertPolya.NativeCoherentMatching

open Matrix Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
  Drk.FPL.KernelJetCarrier Drk.FPL.CarriedAnchorFrame
  Drk.FPL.CommutatorSelection HilbertPolya.NativeReturnResolvent

/-- Four labels generated from the actual half-anchor by the carried return. -/
def markerLabel : Fin 4 → Vec :=
  ![![(1/2 : ℂ), 0], ![0, -(1/2 : ℂ)],
    ![-(1/2 : ℂ), 0], ![0, (1/2 : ℂ)]]

def marker (compact : Bool) (j : Fin 4) : sectionSpan compact :=
  ⟨kernelSection compact 3 (markerLabel j),
    Submodule.subset_span ⟨markerLabel j, rfl⟩⟩

/-- An admitted state of the same actual reproductive construction. -/
def seed (compact : Bool) : State compact Unit :=
  ⟨kernel compact 3, 1, ![1, 0], fun _ => marker compact 0⟩

theorem seed_admitted (compact : Bool) : GluedAdmitted compact Unit (seed compact) := by
  refine ⟨rfl, ?_, ?_⟩
  · norm_num [seed]
  · norm_num [seed, Fin.sum_univ_two]

theorem seed_generator (compact : Bool) :
    stateGenerator (seed compact) = !![0, 1; -1, 0] := by
  change tangentGenerator ![1, 0] (companion 1 ![1, 0]) = _
  rw [tangentGenerator_eq_pairBlock]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pairBlock, companion]

theorem marker_transport (compact : Bool) (j : Fin 4) :
    returnOperator (seed compact) (marker compact j) = marker compact (j + 1) := by
  apply Subtype.ext
  change ((returnOperator (seed compact)
    ⟨kernelSection compact 3 (markerLabel j), _⟩) : Section) = _
  rw [returnOperator_kernelSection, seed_generator]
  change kernelSection compact 3 ((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ).mulVec
      (markerLabel j)) = kernelSection compact 3 (markerLabel (j + 1))
  congr 1
  fin_cases j
  · change (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ).mulVec ![1/2, 0] = ![0, -(1/2)]
    ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ).mulVec ![0, -(1/2)] = ![-(1/2), 0]
    ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ).mulVec ![-(1/2), 0] = ![0, 1/2]
    ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ).mulVec ![0, 1/2] = ![1/2, 0]
    ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Spectral combinations of the four generated sections; no transform is used. -/
def matchedSection (compact : Bool) (z : ℂ) : sectionSpan compact :=
  z ^ 3 • marker compact 0 + z ^ 2 • marker compact 1 +
    z • marker compact 2 + marker compact 3

theorem matchedSection_eigen (compact : Bool) (z : ℂ) (hz : z ^ 4 = 1) :
    returnOperator (seed compact) (matchedSection compact z) =
      z • matchedSection compact z := by
  simp only [matchedSection, map_add, map_smul, marker_transport]
  norm_num only [show (0 : Fin 4) + 1 = 1 from rfl,
    show (1 : Fin 4) + 1 = 2 from rfl, show (2 : Fin 4) + 1 = 3 from rfl,
    show (3 : Fin 4) + 1 = 0 from rfl]
  calc
    _ = z ^ 4 • marker compact 0 + z ^ 3 • marker compact 1 +
        z ^ 2 • marker compact 2 + z • marker compact 3 := by
      rw [hz]
      module
    _ = _ := by module

/-- The four-marker readout is an exact evaluation of the maintained kernel. -/
theorem marker_values (compact : Bool) :
    (fun j : Fin 4 => (marker compact j : Section) (markerLabel 0)) =
      if compact then ![(125/64 : ℂ), 1, 27/64, 1]
      else ![(64/27 : ℂ), 1, 64/125, 1] := by
  funext j
  cases compact <;> fin_cases j <;>
    norm_num [marker, markerLabel, kernelSection, kernel, overlap, Fin.sum_univ_two,
      map_ofNat]

theorem matchedSection_evaluation (compact : Bool) (z : ℂ) :
    (matchedSection compact z : Section) (markerLabel 0) =
      if compact then z ^ 3 * (125/64) + z ^ 2 + z * (27/64) + 1
      else z ^ 3 * (64/27) + z ^ 2 + z * (64/125) + 1 := by
  have h := marker_values compact
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  cases compact <;>
    simp_all [matchedSection, Pi.smul_apply, smul_eq_mul]

/-- These are exactly the four roots of the native return polynomial. -/
theorem fourth_roots (z : ℂ) (hz : z ^ 4 = 1) :
    z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I := by
  have h : (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I) = 0 := by
    calc
      _ = z ^ 4 - 1 := by
        calc
          _ = (z^2 - 1) * (z^2 - Complex.I^2) := by ring
          _ = z^4 - 1 := by rw [Complex.I_sq]; ring
      _ = 0 := by rw [hz, sub_self]
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h)))
  · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h)))

/-- Every root has nonzero retained content, witnessed at the entering label. -/
theorem matchedSection_nonzero (compact : Bool) (z : ℂ) (hz : z ^ 4 = 1) :
    matchedSection compact z ≠ 0 := by
  intro h
  have he := congrArg (fun f : sectionSpan compact => (f : Section) (markerLabel 0)) h
  change (matchedSection compact z : Section) (markerLabel 0) = 0 at he
  rw [matchedSection_evaluation] at he
  rcases fourth_roots z hz with rfl | rfl | rfl | rfl <;> cases compact <;>
    norm_num [Complex.I_sq, Complex.I_pow_three] at he
  all_goals
    have hi := congrArg Complex.im he
    norm_num [Complex.mul_im, Complex.div_im, Complex.I_pow_three, neg_pow] at hi

/-- Necessity and sufficiency on actual sections, for either maintained kernel. -/
theorem actual_matching_iff (compact : Bool) (z : ℂ) :
    (∃ f : sectionSpan compact, f ≠ 0 ∧ returnOperator (seed compact) f = z • f) ↔
      matchingPolynomial z = 0 := by
  constructor
  · rintro ⟨f, hf, hmatch⟩
    exact matchingPolynomial_zero_of_eigenmatching (seed compact)
      (seed_admitted compact) z f hf hmatch
  · intro hz
    have hroot : z ^ 4 = 1 := sub_eq_zero.mp hz
    exact ⟨matchedSection compact z, matchedSection_nonzero compact z hroot,
      matchedSection_eigen compact z hroot⟩

/-- The calculated frame carries the same coherent witnesses to every admitted
state. Thus the matching roots are independent of the seed coordinates. -/
theorem actual_matching_iff_of_admitted {compact : Bool} {Index : Type*}
    (s : State compact Index) (hs : GluedAdmitted compact Index s) (z : ℂ) :
    (∃ f : sectionSpan compact, f ≠ 0 ∧ returnOperator s f = z • f) ↔
      matchingPolynomial z = 0 := by
  constructor
  · rintro ⟨f, hf, hmatch⟩
    exact matchingPolynomial_zero_of_eigenmatching s hs z f hf hmatch
  · intro hz
    obtain ⟨f, hf, he⟩ := (actual_matching_iff compact z).mpr hz
    refine ⟨sectionTransport compact (frame s.phase s.direction) f,
      frame_transport_ne_zero s hs f hf, ?_⟩
    rw [returnOperator_frame_intertwining s hs]
    change sectionTransport compact (stateGenerator (seed compact)) f = z • f at he
    rw [seed_generator] at he
    rw [he]
    rfl

end HilbertPolya.NativeCoherentMatching
