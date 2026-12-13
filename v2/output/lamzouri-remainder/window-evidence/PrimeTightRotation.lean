import PrimeDirectHarmonics
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A four-dimensional representation of a cyclic group

If ζ is a primitive 4L-th root, a shift wrapping with coefficient ζ⁴
has period 4L. Its orbit of the first basis vector uses only zero and
L-th roots of unity. The ambient field is complex, while the orbit
requires only the smaller phases. Everything here is abstract linear
algebra over roots of unity.
-/

noncomputable section

namespace CompactDualSpectrum.Tight

abbrev V4 := Fin 4 → ℂ

def shift (η : ℂ) : Module.End ℂ V4 where
  toFun x := ![η * x 3, x 0, x 1, x 2]
  map_add' x y := by funext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by funext i; fin_cases i <;> simp [mul_left_comm]

def first : V4 := ![1,0,0,0]

theorem shift_four (η : ℂ) : shift η ^ 4 = η • (1 : Module.End ℂ V4) := by
  apply LinearMap.ext
  intro x
  funext j
  fin_cases j <;> rfl

theorem shift_bijective {η : ℂ} (hη : η ≠ 0) : Function.Bijective (shift η) := by
  have hi : Function.Injective (shift η) := by
    intro x y he
    funext j
    fin_cases j
    · exact congrFun he 1
    · exact congrFun he 2
    · exact congrFun he 3
    · exact mul_left_cancel₀ hη (congrFun he 0)
  exact ⟨hi, (LinearMap.injective_iff_surjective).mp hi⟩

theorem shift_pow_bijective {η : ℂ} (hη : η ≠ 0) (k : ℕ) :
    Function.Bijective ⇑(shift η ^ k) := by
  have h : ⇑(shift η ^ k) = (⇑(shift η))^[k] := funext (Module.End.pow_apply _ _)
  rw [h]
  exact (shift_bijective hη).iterate k

def readPhase (ζ : ℂ) (x : V4) : ℂ :=
  x 0 + ζ * x 1 + ζ^2 * x 2 + ζ^3 * x 3

theorem read_shift (ζ : ℂ) (x : V4) :
    readPhase ζ (shift (ζ^4) x) = ζ * readPhase ζ x := by
  change ζ^4 * x 3 + ζ * x 0 + ζ^2 * x 1 + ζ^3 * x 2 = ζ * readPhase ζ x
  unfold readPhase
  ring

theorem read_orbit (ζ : ℂ) (r : ℕ) : readPhase ζ ((shift (ζ^4) ^ r) first) = ζ^r := by
  induction r with
  | zero =>
    rw [pow_zero, Module.End.one_apply, pow_zero]
    change 1 + ζ * 0 + ζ^2 * 0 + ζ^3 * 0 = 1
    ring
  | succ r ih => rw [pow_succ', Module.End.mul_apply, read_shift, ih, pow_succ']

def PhaseOrZero (L : ℕ) (u : ℂ) : Prop := u = 0 ∨ u^L = 1

theorem orbit_entries {L : ℕ} {η : ℂ} (hη : η^L = 1) (r : ℕ) (j : Fin 4) :
    PhaseOrZero L ((shift η ^ r) first j) := by
  induction r generalizing j with
  | zero =>
    rw [pow_zero, Module.End.one_apply]
    fin_cases j
    · exact Or.inr (one_pow L)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply]
    fin_cases j
    · change PhaseOrZero L (η * (shift η ^ r) first 3)
      rcases ih 3 with h | h
      · exact Or.inl (by rw [h, mul_zero])
      · exact Or.inr (by rw [mul_pow, h, hη, mul_one])
    · exact ih 0
    · exact ih 1
    · exact ih 2

theorem shift_period {L : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ (4*L)) :
    shift (ζ^4) ^ (4*L) = 1 := by
  rw [pow_mul, shift_four, smul_pow, one_pow, ← pow_mul, hz.pow_eq_one, one_smul]

theorem orbit_agrees {L : ℕ} [NeZero (4*L)] {ζ : ℂ} (hz : IsPrimitiveRoot ζ (4*L))
    {k r : ℕ} (h : ζ^k = ζ^r) :
    shift (ζ^4) ^ k = shift (ζ^4) ^ r := by
  apply pow_eq_pow_of_modEq _ (shift_period hz)
  change k % (4*L) = r % (4*L)
  have hpos := NeZero.pos (4*L)
  apply hz.pow_inj (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos)
  rw [hz.eq_orderOf, pow_mod_orderOf, pow_mod_orderOf, h]

/-- A relational description avoids making a choice of exponent part of the input. -/
def Represents (ζ w : ℂ) (x : V4) : Prop :=
  (w = 0 ∧ x = 0) ∨ ∃ r : ℕ, ζ^r = w ∧ (shift (ζ^4) ^ r) first = x

variable {L : ℕ} {ζ : ℂ}

theorem represents_exists [NeZero (4*L)] (hz : IsPrimitiveRoot ζ (4*L))
    {w : ℂ} (h : PhaseOrZero (4*L) w) : ∃ x, Represents ζ w x := by
  rcases h with h | h
  · exact ⟨0,Or.inl ⟨h,rfl⟩⟩
  obtain ⟨r,_,hr⟩ := hz.eq_pow_of_pow_eq_one h
  exact ⟨_,Or.inr ⟨r,hr,rfl⟩⟩

theorem Represents.read {w : ℂ} {x : V4} (h : Represents ζ w x) :
    readPhase ζ x = w := by
  rcases h with ⟨rfl,rfl⟩ | ⟨r,rfl,rfl⟩
  · simp [readPhase]
  · exact read_orbit ζ r

theorem Represents.entries (hz : IsPrimitiveRoot ζ (4*L))
    {w : ℂ} {x : V4} (h : Represents ζ w x) (j : Fin 4) : PhaseOrZero L (x j) := by
  rcases h with ⟨_,rfl⟩ | ⟨r,_,rfl⟩
  · exact Or.inl rfl
  · exact orbit_entries (by rw [← pow_mul, hz.pow_eq_one]) r j

theorem Represents.unique [NeZero (4*L)] (hz : IsPrimitiveRoot ζ (4*L))
    {w : ℂ} {x y : V4} (hx : Represents ζ w x) (hy : Represents ζ w y) : x = y := by
  have hn := hz.ne_zero (NeZero.ne (4*L))
  rcases hx with ⟨h,rfl⟩ | ⟨r,h,rfl⟩ <;> rcases hy with ⟨h',rfl⟩ | ⟨s,h',rfl⟩
  · rfl
  · exact (pow_ne_zero s hn (h'.trans h)).elim
  · exact (pow_ne_zero r hn (h.trans h')).elim
  · rw [orbit_agrees hz (h.trans h'.symm)]

theorem Represents.mul_phase {w : ℂ} {x : V4} (h : Represents ζ w x) (k : ℕ) :
    Represents ζ (ζ^k * w) ((shift (ζ^4) ^ k) x) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨r,rfl,rfl⟩
  · exact Or.inl ⟨mul_zero _,map_zero _⟩
  · exact Or.inr ⟨k+r,pow_add _ _ _,by rw [pow_add, Module.End.mul_apply]⟩

/-- Abstract descent from 4L-th roots to four coordinates of period L.
The theorem supplies the same shift for all the actions. -/
theorem phase_descent {X : Type*} [NeZero (4*L)] (hz : IsPrimitiveRoot ζ (4*L))
    (z : X → ℂ) (hr : ∀ P, PhaseOrZero (4*L) (z P)) (hi : Function.Injective z) :
    ∃ v : X → V4, Function.Injective v ∧ (∀ P j, PhaseOrZero L (v P j)) ∧
      (∀ P, z P = 0 → v P = 0) ∧ (∀ P, readPhase ζ (v P) = z P) ∧
      ∀ k : ℕ, ∀ P Q, z Q = ζ^k * z P → (shift (ζ^4) ^ k) (v P) = v Q := by
  choose v hv using fun P => represents_exists hz (hr P)
  have read (P : X) : readPhase ζ (v P) = z P := (hv P).read
  refine ⟨v,?_,fun P => (hv P).entries hz,?_,read,?_⟩
  · intro P Q he
    exact hi (by rw [← read P, ← read Q, he])
  · intro P h
    exact (hv P).unique hz (Or.inl ⟨h,rfl⟩)
  · intro k P Q he
    have hQ := hv Q
    rw [he] at hQ
    exact ((hv P).mul_phase k).unique hz hQ

#print axioms shift_four
#print axioms shift_pow_bijective
#print axioms read_orbit
#print axioms orbit_entries
#print axioms shift_period
#print axioms orbit_agrees
#print axioms phase_descent

end CompactDualSpectrum.Tight

