import PrimeDirectCode
import PrimeDirectOdd

/-!
# Exact scalar classification for the executable encoding

The obstruction holds for the full complex projective group, including
matrices whose entries are unrelated to the field of the coordinates.
-/
namespace CompactDualSpectrum.Direct
open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Plane
open CompactDualSpectrum.Transport
local instance : Fact pR.Prime := ⟨p256_field_prime⟩
local instance : Fact nR.Prime := ⟨order_prime⟩
local instance : Finite P256.E.Point := finite_curve

def Acts (j k : ℕ) : Prop :=
  ∃ (M : Module.End ℂ V) (hM : Function.Injective M),
    ∀ P, Projectivization.map M hM (chart j P) = chart j (k • P)

private theorem scalars_eq (k l : ℕ) (h : (k : ZMod nR) = (l : ZMod nR))
    (P : P256.E.Point) : k • P = l • P := by
  have hd := addOrderOf_dvd_natCard P
  rw [card_points] at hd
  exact nsmul_eq_nsmul_iff_modEq.mpr
    (Nat.ModEq.of_dvd hd ((ZMod.natCast_eq_natCast_iff k l nR).mp h))

theorem scalar_iff (j k : ℕ) :
    Acts j k ↔ (k : ZMod nR) = 1 ∨ (k : ZMod nR) = -1 := by
  constructor
  · rintro ⟨M,hM,h⟩
    let f := fun P : P256.E.Point => k • P
    have hi : Function.Injective f := by
      intro P Q he
      apply chart_injective j
      apply Projectivization.map_injective (τ := RingHom.id ℂ) M hM
      rw [h, h, show k • P = k • Q from he]
    have ha := conic_step (tag j) f M hM h
    have hb := odd_square f hi (nsmul_zero k) (by intro x; simp [f])
      _ (signed_injective j) rfl (signed_neg j) M ha basePoint
    apply sq_eq_one_iff.mp
    apply (scalar_return_iff basePoint base_order k 2).mp
    exact hb
  · rintro (hk | hk)
    · refine ⟨LinearMap.id,Function.injective_id,fun P => ?_⟩
      have he : k • P = P := by simpa using scalars_eq k 1 (by simpa using hk) P
      rw [he, Projectivization.map_id]
      rfl
    · refine ⟨conicDiag (-1),(conicDiag_bijective (by simp)).1,fun P => ?_⟩
      have he : k • P = -P := by
        rw [← add_eq_zero_iff_eq_neg, ← succ_nsmul]
        simpa using scalars_eq (k+1) 0 (by simp [hk]) P
      rw [he]
      exact chart_neg j P

#print axioms scalar_iff

end CompactDualSpectrum.Direct
