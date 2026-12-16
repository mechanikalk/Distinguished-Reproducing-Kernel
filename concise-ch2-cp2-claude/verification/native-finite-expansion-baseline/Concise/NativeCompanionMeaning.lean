import Concise.NativeCompanionCore
import Concise.NativeUniquePairSemantics
import Drk.Papers.NoFreeParameters.CarriedAnchorFrame

/-! The entire encoded unique-pair problem has the exact companion meaning
used in the defining reproductive specification. The bridge uses definitions
and coordinate comparisons, not the historical companion existence laws. -/
noncomputable section
namespace Concise.NativeCompanionMeaning
open NativeGeometryCore NativeGeometrySemantics NativeIdealSemantics
open NativeUniquePairCore NativeUniquePairSemantics NativeCompanionCore
open Drk.FPL.CarriedAnchorFrame

def CoordinateStatement (a b δ : ℂ) : Prop :=
  star a * a + star b * b = 1 →
    ∃! z : ℂ × ℂ, star a * z.1 + star b * z.2 = 0 ∧ a * z.2 - z.1 * b = δ

theorem matrix_iff (ρ : Nat → ℂ) :
    evalMatrix problem ρ ↔ CoordinateStatement (ρ 0) (ρ 1) (ρ 2) := by
  simp [evalMatrix, problem, ContextHolds, EqHolds, NativeCompanionCore.norm, orthogonal,
    determinant, sub, a, b, delta, m0, m1, evalTerm, assignPair,
    Function.update, CoordinateStatement, sub_eq_add_neg]

theorem eval_problem_iff (ρ : Nat → ℂ) :
    evalProblem problem ρ ↔ ∀ a b δ : ℂ, CoordinateStatement a b δ := by
  change (∀ a b δ : ℂ, evalMatrix problem
    (Function.update (Function.update (Function.update ρ 0 a) 1 b) 2 δ)) ↔ _
  simp only [matrix_iff]
  simp

theorem holds_iff_coordinates : HoldsProblem problem ↔
    ∀ a b δ : ℂ, CoordinateStatement a b δ := by
  constructor
  · intro h
    exact (eval_problem_iff (fun _ => 0)).1 (h _)
  · intro h ρ
    exact (eval_problem_iff ρ).2 h

def CompanionRelation (δ : ℂ) (ν μ : Fin 2 → ℂ) : Prop :=
  (∑ i, star (ν i) * μ i) = 0 ∧ (!![ν 0, μ 0; ν 1, μ 1]).det = δ

def FullStatement : Prop :=
  ∀ (δ : ℂ) (ν : Fin 2 → ℂ), (∑ i, Complex.normSq (ν i)) = 1 →
    ∃! μ : Fin 2 → ℂ, CompanionRelation δ ν μ

theorem coordinate_unit_iff (a b : ℂ) :
    star a * a + star b * b = 1 ↔ Complex.normSq a + Complex.normSq b = 1 := by
  have hcast : (((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) = 1) ↔
      Complex.normSq a + Complex.normSq b = 1 := by
    exact_mod_cast (Iff.rfl : Complex.normSq a + Complex.normSq b = 1 ↔
      Complex.normSq a + Complex.normSq b = 1)
  simpa only [Complex.ofReal_add, Complex.normSq_eq_conj_mul_self, Complex.star_def] using hcast

theorem coordinates_iff_full : (∀ a b δ : ℂ, CoordinateStatement a b δ) ↔ FullStatement := by
  constructor
  · intro h δ ν hν
    have hn : star (ν 0) * ν 0 + star (ν 1) * ν 1 = 1 :=
      (coordinate_unit_iff _ _).2 (by simpa only [Fin.sum_univ_two] using hν)
    obtain ⟨z, hz, hu⟩ := h (ν 0) (ν 1) δ hn
    refine ⟨![z.1, z.2], ?_, ?_⟩
    · simpa [CompanionRelation, Fin.sum_univ_two, Matrix.det_fin_two] using hz
    · intro μ hμ
      have hm : star (ν 0) * μ 0 + star (ν 1) * μ 1 = 0 ∧
          ν 0 * μ 1 - μ 0 * ν 1 = δ := by
        simpa [CompanionRelation, Fin.sum_univ_two, Matrix.det_fin_two] using hμ
      have he := hu (μ 0, μ 1) hm
      ext i
      fin_cases i
      · exact congrArg Prod.fst he
      · exact congrArg Prod.snd he
  · intro h a b δ hn
    have hν : (∑ i, Complex.normSq (![a, b] i)) = 1 := by
      simpa [Fin.sum_univ_two] using (coordinate_unit_iff a b).1 hn
    obtain ⟨μ, hμ, hu⟩ := h δ ![a, b] hν
    refine ⟨(μ 0, μ 1), ?_, ?_⟩
    · simpa [CompanionRelation, Fin.sum_univ_two, Matrix.det_fin_two] using hμ
    · intro z hz
      have he : ![z.1, z.2] = μ := hu ![z.1, z.2]
        (by simpa [CompanionRelation, Fin.sum_univ_two, Matrix.det_fin_two] using hz)
      exact Prod.ext (congrArg (fun v : Fin 2 → ℂ => v 0) he)
        (congrArg (fun v : Fin 2 → ℂ => v 1) he)

theorem problem_iff_full : HoldsProblem problem ↔ FullStatement :=
  holds_iff_coordinates.trans coordinates_iff_full

/-- Any accepted certificate gives the full existential-and-unique companion
statement. This implication does not call the distinguished target certificate. -/
theorem full_of_accepted (c : Certificate) (h : NativeUniquePairCore.check c problem = true) :
    FullStatement := (problem_iff_full).1 (check_sound c problem h)

end Concise.NativeCompanionMeaning
