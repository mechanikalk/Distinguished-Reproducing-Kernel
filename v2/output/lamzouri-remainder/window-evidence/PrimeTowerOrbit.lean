import PrimeHesseNine
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# How many conjugates does one chosen lift have?

At exponent r + 1, the principal congruence group acts by conjugation.
If the upper right entry of M is a unit, its orbit has exactly 9^r elements.
This counts a single labelled linear operator, independently of its order.
The identification of this group with geometric monodromy is external.
-/

noncomputable section
namespace CompactDualSpectrum.GridComparison.P256.Hesse.Tower

abbrev R (r : ℕ) := ZMod (3^(r+1))
abbrev Mat (r : ℕ) := Matrix (Fin 2) (Fin 2) (R r)

variable {r : ℕ}

def red (r : ℕ) : R r →+* ZMod 3 :=
  ZMod.castHom (by simp [pow_succ]) (ZMod 3)

abbrev K (r : ℕ) := (red r).toAddMonoidHom.ker

theorem card_digits (r : ℕ) : Nat.card (K r) = 3^r := by
  have hs : Function.Surjective (red r).toAddMonoidHom := ZMod.castHom_surjective (by simp [pow_succ])
  have hq := Nat.card_congr
    (QuotientAddGroup.quotientKerEquivOfSurjective (red r).toAddMonoidHom hs).toEquiv
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (K r)
  rw [hq] at h
  have hR : Nat.card (R r) = 3^(r+1) := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have h3 : Nat.card (ZMod 3) = 3 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hR, h3] at h
  conv_lhs at h => rw [pow_succ']
  exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h).symm

private theorem unit_of_red {x : R r} (h : red r x ≠ 0) : IsUnit x := by
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast] at h
  exact (ZMod.isUnit_iff_coprime a _).mpr
    ((Nat.prime_three.coprime_iff_not_dvd.mpr (mt (ZMod.natCast_eq_zero_iff a 3).mpr h)).symm.pow_right _)

/-- Conjugates by determinant-one matrices that reduce to I. -/
def Orbit (M : Mat r) := {N : Mat r // ∃ G : Mat r,
    (red r).mapMatrix G = 1 ∧ G.det = 1 ∧ G * M = N * G}

variable {M : Mat r}

private theorem invariants (N : Orbit M) :
    (red r).mapMatrix N.val = (red r).mapMatrix M ∧
    N.val.trace = M.trace ∧ N.val.det = M.det := by
  obtain ⟨G, hg, hd, he⟩ := N.property
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_mul, hg, one_mul, mul_one] using
      congrArg (red r).mapMatrix he.symm
  · have ha : G * G.adjugate = 1 := by rw [Matrix.mul_adjugate, hd, one_smul]
    have hb : G.adjugate * G = 1 := by rw [Matrix.adjugate_mul, hd, one_smul]
    calc
      N.val.trace = (N.val * G * G.adjugate).trace := by rw [mul_assoc, ha, mul_one]
      _ = ((M * G.adjugate) * G).trace := by
        rw [← he, mul_assoc, Matrix.trace_mul_comm]
      _ = M.trace := by rw [mul_assoc, hb, mul_one]
  · simpa only [Matrix.det_mul, hd, one_mul, mul_one] using congrArg Matrix.det he.symm

private theorem residual (N : Orbit M) (i j : Fin 2) :
    red r (N.val i j) = red r (M i j) :=
  congrArg (fun X : Mat3 => X i j) (invariants N).1

/-- All remaining entries are forced by the first row, trace and determinant. -/
def row (N : Orbit M) : K r × K r :=
  (⟨N.val 0 0 - M 0 0, show red r _ = 0 by rw [map_sub, residual, sub_self]⟩,
   ⟨N.val 0 1 - M 0 1, show red r _ = 0 by rw [map_sub, residual, sub_self]⟩)

private theorem row_injective (h : red r (M 0 1) ≠ 0) :
    Function.Injective (row (M := M)) := by
  intro N P he
  have ha : N.val 0 0 = P.val 0 0 := sub_left_inj.mp
    (show N.val 0 0 - M 0 0 = P.val 0 0 - M 0 0 from
      congrArg (fun x : K r × K r => x.1.val) he)
  have hb : N.val 0 1 = P.val 0 1 := sub_left_inj.mp
    (show N.val 0 1 - M 0 1 = P.val 0 1 - M 0 1 from
      congrArg (fun x : K r × K r => x.2.val) he)
  have ht := (invariants N).2.1.trans (invariants P).2.1.symm
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, ha] at ht
  have hd := add_left_cancel ht
  have heq := (invariants N).2.2.trans (invariants P).2.2.symm
  rw [Matrix.det_fin_two, Matrix.det_fin_two, ha, hb, hd] at heq
  have hu : IsUnit (P.val 0 1) := unit_of_red (by rw [residual]; exact h)
  have hc := hu.mul_left_cancel (sub_right_inj.mp heq)
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private def diag (s : K r) := 1 + s.val

private theorem diag_red (s : K r) : red r (diag s) = 1 := by
  have h : red r s.val = 0 := s.property
  simp [diag,h]

private theorem diag_unit (s : K r) : IsUnit (diag s) :=
  unit_of_red (by rw [diag_red]; exact one_ne_zero)

private def invDiag (s : K r) : R r := ↑((diag_unit s).unit⁻¹)

private theorem diag_inv (s : K r) : diag s * invDiag s = 1 :=
  (diag_unit s).unit.mul_inv

private theorem inv_red (s : K r) : red r (invDiag s) = 1 := by
  simpa only [map_mul, diag_red, one_mul, map_one] using congrArg (red r) (diag_inv s)

private def frame (s z : K r) : Mat r := !![diag s, 0; z.val, invDiag s]

private theorem frame_good (s z : K r) :
    (red r).mapMatrix (frame s z) = 1 ∧ (frame s z).det = 1 := by
  have hz : red r z.val = 0 := z.property
  constructor
  · change (frame s z).map (red r) = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [frame, Matrix.map_apply, diag_red, inv_red, hz]
  · simp [frame, Matrix.det_fin_two, diag_inv]

def act (M : Mat r) (x : K r × K r) : Orbit M :=
  let G := frame x.1 x.2
  ⟨G * M * G.adjugate, G, (frame_good x.1 x.2).1, (frame_good x.1 x.2).2, by
    rw [mul_assoc, Matrix.adjugate_mul, (frame_good x.1 x.2).2, one_smul, mul_one]⟩

private theorem act_right (M : Mat r) (s z : K r) :
    (act M (s,z)).val 0 1 = diag s ^ 2 * M 0 1 := by
  simp only [act, Matrix.mul_apply, Fin.sum_univ_two]
  simp [frame, Matrix.adjugate_fin_two]
  ring

private theorem act_left (M : Mat r) (s z : K r) :
    (act M (s,z)).val 0 0 =
      diag s * M 0 0 * invDiag s - (diag s * M 0 1) * z.val := by
  simp only [act, Matrix.mul_apply, Fin.sum_univ_two]
  simp [frame, Matrix.adjugate_fin_two, sub_eq_add_neg]

private theorem act_injective (h : red r (M 0 1) ≠ 0) :
    Function.Injective (act M) := by
  rintro ⟨s,z⟩ ⟨u,v⟩ he
  have hb := congrArg (fun N : Orbit M => N.val 0 1) he
  change (act M (s,z)).val 0 1 = (act M (u,v)).val 0 1 at hb
  rw [act_right, act_right] at hb
  have hs := (unit_of_red h).mul_right_cancel hb
  have hu : IsUnit (diag s + diag u) := unit_of_red (by
    rw [map_add, diag_red, diag_red]; decide)
  have hd : diag s = diag u := by
    apply hu.mul_right_cancel
    linear_combination hs
  have hsu : s = u := Subtype.ext (add_left_cancel hd)
  subst u
  have ha := congrArg (fun N : Orbit M => N.val 0 0) he
  change (act M (s,z)).val 0 0 = (act M (s,v)).val 0 0 at ha
  rw [act_left, act_left] at ha
  have hz : z = v :=
    Subtype.ext (((diag_unit s).mul (unit_of_red h)).mul_left_cancel (sub_right_inj.mp ha))
  rw [hz]

/-- The size of the orbit of a lift at *every* exponent. This applies
to both orientations of the Hesse action in the Jordan basis. -/
theorem orbit_card (M : Mat r) (h : red r (M 0 1) ≠ 0) : Nat.card (Orbit M) = 9^r := by
  letI : Finite (Orbit M) := Finite.of_injective row (row_injective h)
  have he : Nat.card (Orbit M) = Nat.card (K r × K r) :=
    le_antisymm (Nat.card_le_card_of_injective row (row_injective h))
      (Nat.card_le_card_of_injective (act M) (act_injective h))
  rw [he, Nat.card_prod, card_digits, ← mul_pow]
  rfl

theorem orbit_of_turn (M : Mat r) (h : (red r).mapMatrix M = turn ∨
    (red r).mapMatrix M = turn^2) : Nat.card (Orbit M) = 9^r := by
  apply orbit_card
  change (red r).mapMatrix M 0 1 ≠ 0
  rcases h with h|h <;> rw [h] <;> decide +kernel

/-- A single integer matrix gives compatible geometric examples in a
chosen basis. There is no assertion that this basis respects Frobenius. -/
def model (r : ℕ) : Mat r := !![1, -1; 3, -2]

theorem model_properties (r : ℕ) :
    (red r).mapMatrix (model r) = turn ∧
    model r ^ 2 + model r + 1 = 0 ∧ model r ^ 3 = 1 ∧ model r ≠ 1 ∧
    Nat.card (Orbit (model r)) = 9^r := by
  have hr : (red r).mapMatrix (model r) = turn := by
    change (model r).map (red r) = turn
    ext i j
    fin_cases i <;> fin_cases j <;> simp [model, turn, map_ofNat] <;> decide
  have hc : model r ^ 2 + model r + 1 = 0 := by
    rw [sq]
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [model] <;> ring
  refine ⟨hr, hc, ?_, ?_, orbit_of_turn _ (Or.inl hr)⟩
  · calc
      _ = (model r ^ 2 + model r + 1) * (model r - 1) + 1 := by noncomm_ring
      _ = _ := by rw [hc, zero_mul, zero_add]
  · intro he
    rw [he, map_one] at hr
    exact turn_relations.2.1 hr.symm

/-- No fixed finite degree accommodates this orbit size at every level. -/
theorem no_fixed_degree (D : ℕ) :
    ∃ R₀ : ℕ, ∀ r ≥ R₀, ∀ M : Mat r, red r (M 0 1) ≠ 0 → D < Nat.card (Orbit M) := by
  refine ⟨D, ?_⟩
  intro r hr M hm
  rw [orbit_card M hm]
  exact lt_of_le_of_lt hr (Nat.lt_pow_self (by decide : 1 < 9))


/-- A nonscalar cyclic lift has the predicted trace and determinant,
by two entries of the cyclotomic identity alone. -/
theorem cyclotomic_invariants (M : Mat r) (h : red r (M 0 1) ≠ 0)
    (hc : M^2 + M + 1 = 0) : M.trace = -1 ∧ M.det = 1 := by
  have ho := congrArg (fun X : Mat r => X 0 1) hc
  have hd := congrArg (fun X : Mat r => X 0 0) hc
  simp [sq, Matrix.mul_apply, Fin.sum_univ_two] at ho hd
  have ht : M 0 0 + M 1 1 = -1 := by
    apply (unit_of_red h).mul_right_cancel
    linear_combination ho
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  refine ⟨ht, ?_⟩
  linear_combination (M 0 0) * ht - hd

/-- The geometric interpretation uses equality of degree and determinant
on torsion, and excludes degree one by the automorphism calculation. -/
theorem degree_of_cyclotomic (M : Mat r) (h : red r (M 0 1) ≠ 0)
    (hc : M^2 + M + 1 = 0) (d : ℕ) (hd : 1 < d) (he : (d : R r) = M.det) :
    3^(r+1) + 1 ≤ d := by
  have hz : ((d - 1 : ℕ) : R r) = 0 := by
    rw [Nat.cast_sub hd.le, he, (cyclotomic_invariants M h hc).2, Nat.cast_one, sub_self]
  have := Nat.le_of_dvd (by omega : 0 < d - 1)
    ((ZMod.natCast_eq_zero_iff (d - 1) (3^(r+1))).mp hz)
  omega


/-- Coordinates on an orbit. Every admissible first row occurs exactly
once. A lower triangular frame carrying the original operator to it is
also unique when its diagonal is 1 modulo 3. -/
theorem orbit_coordinates (M : Mat r) (h : red r (M 0 1) ≠ 0) :
    Function.Bijective (row (M := M)) ∧ Function.Bijective (act M) := by
  letI : Finite (Orbit M) := Finite.of_injective row (row_injective h)
  have he : Nat.card (Orbit M) = Nat.card (K r × K r) := by
    rw [orbit_card M h, Nat.card_prod, card_digits, ← mul_pow]
    rfl
  exact ⟨(Nat.bijective_iff_injective_and_card _).mpr ⟨row_injective h, he⟩,
    (Nat.bijective_iff_injective_and_card _).mpr ⟨act_injective h, he.symm⟩⟩

/-- With a unit upper-right entry, trace, determinant and reduction
characterize the orbit under the principal congruence group. -/
theorem orbit_iff (M N : Mat r) (h : red r (M 0 1) ≠ 0) :
    (∃ G : Mat r, (red r).mapMatrix G = 1 ∧ G.det = 1 ∧ G * M = N * G) ↔
    ((red r).mapMatrix N = (red r).mapMatrix M ∧
      N.trace = M.trace ∧ N.det = M.det) := by
  refine ⟨fun he => invariants (M := M) ⟨N,he⟩, ?_⟩
  rintro ⟨hr,ht,hd⟩
  have hn (j : Fin 2) : N 0 j - M 0 j ∈ K r := by
    change red r (N 0 j - M 0 j) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun X : Mat3 => X 0 j) hr
  obtain ⟨P,hP⟩ := (orbit_coordinates M h).1.2
    (⟨N 0 0 - M 0 0,hn 0⟩,⟨N 0 1 - M 0 1,hn 1⟩)
  have ha : P.val 0 0 = N 0 0 := sub_left_inj.mp
    (show P.val 0 0 - M 0 0 = N 0 0 - M 0 0 from
      congrArg (fun x : K r × K r => x.1.val) hP)
  have hb : P.val 0 1 = N 0 1 := sub_left_inj.mp
    (show P.val 0 1 - M 0 1 = N 0 1 - M 0 1 from
      congrArg (fun x : K r × K r => x.2.val) hP)
  have ht' := ht.trans (invariants P).2.1.symm
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, ha] at ht'
  have he := add_left_cancel ht'
  have hd' := hd.trans (invariants P).2.2.symm
  rw [Matrix.det_fin_two, Matrix.det_fin_two, ha, hb, he] at hd'
  have hu : IsUnit (N 0 1) := unit_of_red (by rw [← hb, residual]; exact h)
  have hc := hu.mul_left_cancel (sub_right_inj.mp hd')
  have heq : N = P.val := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | assumption | symm; assumption
  rw [heq]
  exact P.property

theorem model_orbit_iff (N : Mat r) :
    (∃ G : Mat r, (red r).mapMatrix G = 1 ∧ G.det = 1 ∧ G * model r = N * G) ↔
    ((red r).mapMatrix N = turn ∧ N.trace = -1 ∧ N.det = 1) := by
  have ht : (model r).trace = -1 := by simp [model,Matrix.trace_fin_two]; ring
  have hd : (model r).det = 1 := by simp [model,Matrix.det_fin_two]; ring
  rw [orbit_iff, (model_properties r).1, ht, hd]
  simp [model]

end CompactDualSpectrum.GridComparison.P256.Hesse.Tower

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.card_digits
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.orbit_card
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.orbit_of_turn
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.model_properties
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.no_fixed_degree
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.cyclotomic_invariants
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.degree_of_cyclotomic
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.orbit_coordinates
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.orbit_iff
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.model_orbit_iff

