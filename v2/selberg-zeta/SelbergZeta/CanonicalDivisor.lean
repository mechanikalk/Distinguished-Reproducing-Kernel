import SelbergZeta.CanonicalProduct
import Mathlib.Analysis.Analytic.Order
import Mathlib.Data.Set.Card

/-!
The zero set and zero multiplicities of the constructed canonical product.
No assertion that a Laplace spectrum or the Selberg Euler product equals this
canonical product is made. The divisor is derived from convergent factors.
-/

noncomputable section

open Complex Filter Topology

namespace SelbergZeta

variable {I : Type*}

theorem canonicalProduct_ne_zero (a : I → ℂ)
    (ha : Summable fun i ↦ ‖a i‖ ^ 2) (z : ℂ) (hz : ∀ i, a i * z ≠ 1) :
    canonicalProduct a z ≠ 0 := by
  have h := tprod_one_add_ne_zero_of_summable
    (f := fun i ↦ canonicalFactor (a i * z) - 1)
    (fun i ↦ by
      simpa only [add_sub_cancel] using mt (canonicalFactor_eq_zero_iff (a i * z)).mp (hz i))
    (summable_norm_canonicalFactor_sub_one a ha z)
  simpa only [add_sub_cancel, canonicalProduct] using h

theorem canonicalProduct_eq_zero_iff (a : I → ℂ)
    (ha : Summable fun i ↦ ‖a i‖ ^ 2) (z : ℂ) :
    canonicalProduct a z = 0 ↔ ∃ i, a i * z = 1 := by
  constructor
  · contrapose!
    exact canonicalProduct_ne_zero a ha z
  · rintro ⟨i, hi⟩
    exact tprod_of_exists_eq_zero ⟨i, (canonicalFactor_eq_zero_iff _).mpr hi⟩

/-- Each nonzero spectral parameter has only finitely many repeated occurrences. -/
theorem finite_canonical_zero_indices (a : I → ℂ)
    (ha : Summable fun i ↦ ‖a i‖ ^ 2) (z : ℂ) : {i | a i * z = 1}.Finite := by
  by_cases hz : z = 0
  · simp [hz]
  have hi (i : {i | a i * z = 1}) : a i = z⁻¹ := by
    calc
      a i = (a i * z) * z⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hz, mul_one]
      _ = z⁻¹ := by rw [i.2, one_mul]
  have hsum : Summable (fun _ : {i | a i * z = 1} ↦ ‖z⁻¹‖ ^ 2) := by
    exact (ha.subtype {i | a i * z = 1}).congr (fun i ↦ by simp only [Function.comp_apply, hi i])
  haveI : Finite {i | a i * z = 1} :=
    Finite.of_summable_const (sq_pos_of_pos (norm_pos_iff.mpr (inv_ne_zero hz))) hsum
  exact Set.toFinite _

theorem canonicalFactor_analyticOrderAt {a z : ℂ} (h : a * z = 1) :
    analyticOrderAt (fun w ↦ canonicalFactor (a * w)) z = 1 := by
  have ha : a ≠ 0 := by intro ha; simp [ha] at h
  have hl : AnalyticAt ℂ (fun w : ℂ ↦ 1 - a * w) z := by fun_prop
  have he : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (a * w)) z := by fun_prop
  have hd : HasDerivAt (fun w : ℂ ↦ 1 - a * w) (-a) z := by
    simpa using ((hasDerivAt_id z).const_mul a).const_sub 1
  have ho := hl.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (by simp [h]) (hd.deriv.trans_ne (neg_ne_zero.mpr ha))
  change analyticOrderAt ((fun w : ℂ ↦ 1 - a * w) * (fun w ↦ Complex.exp (a * w))) z = 1
  rw [analyticOrderAt_mul hl he, ho, he.analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero _),
    add_zero]

/-- Splitting off any finite set of factors preserves the convergent product. -/
theorem canonicalProduct_split (a : I → ℂ) (ha : Summable fun i ↦ ‖a i‖ ^ 2)
    (S : Finset I) (z : ℂ) :
    canonicalProduct a z = (∏ i ∈ S, canonicalFactor (a i * z)) *
      canonicalProduct (fun i : {i // i ∉ S} ↦ a i) z := by
  classical
  have h := Multipliable.tprod_mul_tprod_compl
    (f := fun i ↦ canonicalFactor (a i * z)) (s := (S : Set I))
    (multipliable_canonicalFactor (fun i : (S : Set I) ↦ a i) (ha.subtype _) z)
    (multipliable_canonicalFactor (fun i : ↥((S : Set I)ᶜ) ↦ a i) (ha.subtype _) z)
  have hS : (∏' i : (S : Set I), canonicalFactor (a i * z)) =
      ∏ i ∈ S, canonicalFactor (a i * z) :=
    Finset.tprod_subtype' S (fun i ↦ canonicalFactor (a i * z))
  change (∏' i : (S : Set I), canonicalFactor (a i * z)) *
      canonicalProduct (fun i : {i // i ∉ S} ↦ a i) z = canonicalProduct a z at h
  rw [hS] at h
  exact h.symm

theorem finite_canonicalProduct_order (a : I → ℂ) (z : ℂ) (S : Finset I)
    (hS : ∀ i ∈ S, a i * z = 1) :
    analyticOrderAt (fun w ↦ ∏ i ∈ S, canonicalFactor (a i * w)) z = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [analyticOrderAt_eq_zero]
  | @insert i S hi ih =>
    have heq : (fun w ↦ ∏ j ∈ insert i S, canonicalFactor (a j * w)) =
        (fun w ↦ canonicalFactor (a i * w)) *
          (fun w ↦ ∏ j ∈ S, canonicalFactor (a j * w)) := by
      ext w
      simp only [Finset.prod_insert hi, Pi.mul_apply]
    rw [heq, analyticOrderAt_mul (by unfold canonicalFactor; fun_prop)
      (by unfold canonicalFactor; fun_prop),
      canonicalFactor_analyticOrderAt (hS i (Finset.mem_insert_self _ _)),
      ih (fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))]
    simp [Finset.card_insert_of_notMem hi, add_comm]

/-- Every zero has exactly the multiplicity of its repeated vanishing factors. -/
theorem canonicalProduct_analyticOrderAt (a : I → ℂ)
    (ha : Summable fun i ↦ ‖a i‖ ^ 2) (z : ℂ) :
    analyticOrderAt (canonicalProduct a) z = {i | a i * z = 1}.encard := by
  classical
  let hfinite := finite_canonical_zero_indices a ha z
  let S := hfinite.toFinset
  have hS (i : I) : i ∈ S ↔ a i * z = 1 := by simp [S]
  have hc : canonicalProduct (fun i : {i // i ∉ S} ↦ a i) z ≠ 0 :=
    canonicalProduct_ne_zero _ (ha.subtype _) z (fun i ↦ by
      intro hi
      exact i.2 ((hS i).mpr hi))
  have hca := (differentiable_canonicalProduct (fun i : {i // i ∉ S} ↦ a i)
    (ha.subtype _)).analyticAt z
  have heq : canonicalProduct a =
      (fun w ↦ ∏ i ∈ S, canonicalFactor (a i * w)) *
        canonicalProduct (fun i : {i // i ∉ S} ↦ a i) :=
    funext (canonicalProduct_split a ha S)
  rw [heq, analyticOrderAt_mul (by unfold canonicalFactor; fun_prop) hca,
    hca.analyticOrderAt_eq_zero.mpr hc, add_zero,
    finite_canonicalProduct_order a z S (fun i hi ↦ (hS i).mp hi)]
  exact hfinite.encard_eq_coe_toFinset_card.symm

end SelbergZeta
