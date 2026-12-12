import Drk.Papers.NoFreeParameters.GeneratedSectionPresentations

/-! Arbitrary finite rows and the source's finitely supported presentations
describe exactly the same sections. The coefficient conversion is uniform in
the label family, so it also preserves moved labels and their collisions.
No distinct-label, nonzero-coefficient or fixed-length restriction is imposed. -/
noncomputable section
namespace Concise.NativeSectionRows
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.KernelJetCarrier
open Drk.FPL.GeneratedSectionPresentations

abbrev Point := ℂ × ℂ
abbrev Row := ℂ × Point

def pointOf (p : Point) : Vec := ![p.1, p.2]
def pairOf (v : Vec) : Point := (v 0, v 1)

theorem pointOf_pairOf (v : Vec) : pointOf (pairOf v) = v := by
  ext i
  fin_cases i <;> rfl

theorem pairOf_pointOf (p : Point) : pairOf (pointOf p) = p := by
  cases p
  rfl

def coefficients : List Row → Vec →₀ ℂ
  | [] => 0
  | row :: rows => Finsupp.single (pointOf row.2) row.1 + coefficients rows

def sumWith {M : Type*} [AddCommMonoid M] [Module ℂ M] (atoms : Vec → M) : List Row → M
  | [] => 0
  | row :: rows => row.1 • atoms (pointOf row.2) + sumWith atoms rows

theorem sumWith_eq_linearCombination {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (atoms : Vec → M) (rows : List Row) :
    sumWith atoms rows = Finsupp.linearCombination ℂ atoms (coefficients rows) := by
  induction rows with
  | nil => simp only [sumWith, coefficients, map_zero]
  | cons row rows ih =>
    simp only [sumWith, coefficients, map_add, Finsupp.linearCombination_single, ih]

def pairSumWith {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (atoms : Point → M) (rows : List Row) : M :=
  rows.foldr (fun row acc => row.1 • atoms row.2 + acc) 0

theorem pairSumWith_eq_linearCombination {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (atoms : Point → M) (rows : List Row) :
    pairSumWith atoms rows =
      Finsupp.linearCombination ℂ (fun w => atoms (pairOf w)) (coefficients rows) := by
  induction rows with
  | nil => simp only [pairSumWith, List.foldr_nil, coefficients, map_zero]
  | cons row rows ih =>
    simp only [pairSumWith, List.foldr_cons, coefficients, map_add,
      Finsupp.linearCombination_single, pairOf_pointOf] at ih ⊢
    rw [ih]

theorem coefficients_surjective (c : Vec →₀ ℂ) : ∃ rows, coefficients rows = c := by
  induction c using Finsupp.induction with
  | zero => exact ⟨[], rfl⟩
  | single_add w a c _ _ ih =>
    obtain ⟨rows, hr⟩ := ih
    exact ⟨(a, pairOf w) :: rows, by simp only [coefficients, pointOf_pairOf, hr]⟩

def evalRows (compact : Bool) (rows : List Row) (z : Vec) : ℂ :=
  rows.foldr (fun r acc => r.1 * kernel compact 3 z (pointOf r.2) + acc) 0

def rowSection (compact : Bool) (rows : List Row) : Section := sumWith (kernelSection compact 3) rows

theorem rowSection_apply (compact : Bool) (rows : List Row) (z : Vec) :
    rowSection compact rows z = evalRows compact rows z := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [rowSection, sumWith, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      kernelSection, evalRows, List.foldr_cons] at ih ⊢
    rw [ih]

theorem rowSection_eq_linearCombination (compact : Bool) (rows : List Row) :
    rowSection compact rows =
      Finsupp.linearCombination ℂ (kernelSection compact 3) (coefficients rows) :=
  sumWith_eq_linearCombination _ rows

def Generated (compact : Bool) (f : Section) : Prop :=
  ∃ rows, rowSection compact rows = f

theorem generated_iff_mem (compact : Bool) (f : Section) :
    Generated compact f ↔ f ∈ sectionSpan compact := by
  constructor
  · rintro ⟨rows, rfl⟩
    rw [rowSection_eq_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum]
    apply Submodule.sum_mem
    intro w _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨w, rfl⟩
  · intro hf
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
    obtain ⟨rows, hr⟩ := coefficients_surjective c
    refine ⟨rows, ?_⟩
    rw [rowSection_eq_linearCombination, hr]
    exact hc

/-- This is the point-pair function predicate used by the joint language. -/
def PairGenerated (compact : Bool) (f : Point → ℂ) : Prop :=
  ∃ rows, ∀ z, f z = evalRows compact rows (pointOf z)

theorem represents_iff_section (compact : Bool) (rows : List Row) (f : Section) :
    (∀ z, f (pointOf z) = evalRows compact rows (pointOf z)) ↔
      rowSection compact rows = f := by
  constructor
  · intro h
    funext z
    have hz := h (pairOf z)
    rw [pointOf_pairOf] at hz
    exact (rowSection_apply compact rows z).trans hz.symm
  · intro h z
    rw [← h]
    exact rowSection_apply compact rows (pointOf z)

theorem pairGenerated_iff_mem (compact : Bool) (f : Section) :
    PairGenerated compact (fun z => f (pointOf z)) ↔ f ∈ sectionSpan compact := by
  rw [← generated_iff_mem]
  constructor
  · rintro ⟨rows, h⟩
    refine ⟨rows, ?_⟩
    funext z
    have hz := h (pairOf z)
    change f (pointOf (pairOf z)) = evalRows compact rows (pointOf (pairOf z)) at hz
    rw [pointOf_pairOf] at hz
    exact (rowSection_apply compact rows z).trans hz.symm
  · rintro ⟨rows, h⟩
    refine ⟨rows, fun z => ?_⟩
    change f (pointOf z) = evalRows compact rows (pointOf z)
    rw [← h]
    exact rowSection_apply compact rows (pointOf z)

def expansionOfRows (compact : Bool) (f : sectionSpan compact) (rows : List Row)
    (h : rowSection compact rows = (f : Section)) : Expansion compact f :=
  ⟨coefficients rows, (rowSection_eq_linearCombination compact rows).symm.trans h⟩

theorem rows_of_expansion (compact : Bool) (f : sectionSpan compact) (p : Expansion compact f) :
    ∃ rows, coefficients rows = p.val ∧ rowSection compact rows = (f : Section) := by
  obtain ⟨rows, hr⟩ := coefficients_surjective p.val
  exact ⟨rows, hr, by rw [rowSection_eq_linearCombination, hr]; exact p.property⟩

/-- The all-presentation quantifier is unchanged for any alternative label
family, including an arbitrary movement of labels with collisions. -/
theorem all_rows_iff_all_expansions {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (compact : Bool) (f : sectionSpan compact) (atoms : Vec → M) (value : M) :
    (∀ rows, rowSection compact rows = (f : Section) → sumWith atoms rows = value) ↔
      ∀ p : Expansion compact f, Finsupp.linearCombination ℂ atoms p.val = value := by
  constructor
  · intro h p
    obtain ⟨rows, hr, hf⟩ := rows_of_expansion compact f p
    have he := h rows hf
    rwa [sumWith_eq_linearCombination, hr] at he
  · intro h rows hf
    exact (sumWith_eq_linearCombination atoms rows).trans
      (h (expansionOfRows compact f rows hf))

theorem all_pair_rows_iff_all_expansions {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (compact : Bool) (f : sectionSpan compact) (atoms : Point → M) (value : M) :
    (∀ rows, (∀ z, (f : Section) (pointOf z) = evalRows compact rows (pointOf z)) →
      pairSumWith atoms rows = value) ↔
      ∀ p : Expansion compact f,
        Finsupp.linearCombination ℂ (fun w => atoms (pairOf w)) p.val = value := by
  simp only [represents_iff_section, pairSumWith_eq_linearCombination]
  constructor
  · intro h p
    obtain ⟨rows, hr, hf⟩ := rows_of_expansion compact f p
    simpa only [hr] using h rows hf
  · intro h rows hf
    exact h (expansionOfRows compact f rows hf)

end Concise.NativeSectionRows
