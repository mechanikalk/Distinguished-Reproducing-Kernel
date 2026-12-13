import PrimeHesseLoops

/-!
# A genuine three-cycle of members, with trivial three-step return

The projective geometry supplies a faithful action on the marked flexes,
the existence of the chosen projectivity, and the two-element stabilizer
of the original cubic. The group argument below uses precisely those
inputs. In the application the parameter "none" denotes the original E.
-/

namespace CompactDualSpectrum.GridComparison.P256.Hesse

variable {G L : Type*} [Group G] [MulAction G L]

theorem member_cycle (ρ : G →* Mat3) (hfaith : Function.Injective ρ)
    (l : L) (hstab : ∀ g : G, g • l = l → ρ g = 1 ∨ ρ g = -1)
    (g : G) (ht : ρ g = turn) :
    g^3 = 1 ∧ g • l ≠ l ∧ g^2 • l ≠ l ∧ g • l ≠ g^2 • l := by
  have hc : g^3 = 1 := hfaith (by rw [map_pow, ht, turn_relations.1, map_one])
  have hm : g • l ≠ l := by
    intro he
    have h := hstab g he
    rw [ht] at h
    exact (by decide +kernel : ¬(turn = 1 ∨ turn = -1)) h
  have hs : g • (g^2 • l) = l := by rw [← mul_smul, ← pow_succ', hc, one_smul]
  refine ⟨hc,hm,fun h => hm (by rwa [h] at hs),?_⟩
  intro he
  rw [sq, mul_smul] at he
  exact hm ((MulAction.injective g) he).symm

/-- The composition of an arbitrary loop fixing the original member has
square one. If it also has cube one, faithfulness forces the identity. -/
theorem closed_loop (ρ : G →* Mat3) (hfaith : Function.Injective ρ)
    (l : L) (hstab : ∀ g : G, g • l = l → ρ g = 1 ∨ ρ g = -1)
    (g : G) (hg : g • l = l) :
    g^2 = 1 ∧ (g^3 = 1 → g = 1) := by
  have h₂ : g^2 = 1 := by
    apply hfaith
    rw [map_pow, map_one]
    rcases hstab g hg with h|h <;> rw [h] <;> simp
  exact ⟨h₂, fun h => by rwa [pow_succ, h₂, one_mul] at h⟩

/-- If two distinct finite same-j members occur, exactly one can be
realized over a rational slope, regardless of the direction of travel. -/
theorem one_rational_partner
    (bound : ∀ a b c : F, SameJ a → SameJ b → SameJ c → a = b ∨ a = c ∨ b = c)
    (a b : F) (ha : SameJ a) (hb : SameJ b) (hab : a ≠ b) :
    ((∃ m : F, -m^2 = a) ∧ (∀ m : F, -m^2 ≠ b)) ∨
    ((∃ m : F, -m^2 = b) ∧ (∀ m : F, -m^2 ≠ a)) := by
  have h := (unique_slope_member bound).1
  rcases (h a).mp ha with rfl|rfl <;> rcases (h b).mp hb with rfl|rfl
  · exact (hab rfl).elim
  · exact Or.inl ⟨first_is_slope,second_not_slope⟩
  · exact Or.inr ⟨first_is_slope,second_not_slope⟩
  · exact (hab rfl).elim

/-- Two algebraic expressions agree on every flex but have opposite
extremes of behaviour on the rational group. The assumption is the
Frobenius polynomial applied to points of the geometric group. -/
theorem same_flex_different_return {A : Type*} [AddCommGroup A] (π : A →+ A)
    (hπ : ∀ x, π (π x) - t • π x + (pR : ℤ) • x = 0) :
    (∀ x, (3:ℕ) • x = 0 → π (π x) = π x - x) ∧
    (∀ x, π x = x → π (π x) = x ∧ π x - x = 0 ∧ -π x = -x) := by
  constructor
  · intro x hx
    have reduce_coeff (a : ℤ) (h : (3:ℤ) ∣ a-1) : a • x = x := by
      obtain ⟨k,hk⟩ := h
      have h₀ : (3:ℤ) • x = 0 := by exact_mod_cast hx
      rw [show a = k*3+1 by rw [mul_comm, ← hk]; abel,
        add_smul, mul_smul, h₀, smul_zero, one_smul, zero_add]
    have he := hπ x
    rw [← map_zsmul, reduce_coeff t (by decide +kernel),
      reduce_coeff (pR:ℤ) (by decide +kernel)] at he
    exact sub_eq_zero.mp ((show π (π x) - (π x - x) = π (π x) - π x + x by abel).trans he)
  · intro x hx
    simp [hx]

end CompactDualSpectrum.GridComparison.P256.Hesse

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.member_cycle
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.closed_loop
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.one_rational_partner
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.same_flex_different_return
