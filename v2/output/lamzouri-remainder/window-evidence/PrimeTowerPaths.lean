import PrimeHesseNine

/-!
# Intertwiners along finite paths of monodromy representations

Each vertex records the actions of the same two loops in a chosen frame.
Each arrow intertwines the two actions at its endpoints. The intermediate
frames may vary, and individual arrows need not be invertible. Projection
to level nine is an explicit multiplicative compatibility hypothesis.
-/

namespace CompactDualSpectrum.GridComparison.P256.Hesse

structure LoopPair (R : Type*) where
  first : R
  second : R

def baseLoops : LoopPair Mat9 := ⟨upper, lower⟩

variable {R S : Type*} [Monoid R] [Monoid S]

def LoopPair.map (ρ : R →* S) (u : LoopPair R) : LoopPair S :=
  ⟨ρ u.first, ρ u.second⟩

def IntertwinesPair (u v : LoopPair R) (M : R) : Prop :=
  M * u.first = v.first * M ∧ M * u.second = v.second * M

/-- Arrows act on the left in chronological order. -/
inductive TowerPath : LoopPair R → LoopPair R → R → Prop
  | nil (u : LoopPair R) : TowerPath u u 1
  | step {u v w : LoopPair R} {M N : R} :
      TowerPath u v M → IntertwinesPair v w N → TowerPath u w (N*M)

namespace TowerPath

variable {u v w : LoopPair R} {M N : R}

theorem intertwines (h : TowerPath u v M) : IntertwinesPair u v M := by
  induction h with
  | nil => simp [IntertwinesPair]
  | step _ h ih =>
    constructor
    · rw [mul_assoc, ih.1, ← mul_assoc, h.1, mul_assoc]
    · rw [mul_assoc, ih.2, ← mul_assoc, h.2, mul_assoc]

theorem append (h : TowerPath u v M) (g : TowerPath v w N) :
    TowerPath u w (N*M) := by
  induction g with
  | nil => simpa using h
  | step _ e ih =>
    rw [mul_assoc]
    exact .step ih e

theorem map (h : TowerPath u v M) (ρ : R →* S) :
    TowerPath (u.map ρ) (v.map ρ) (ρ M) := by
  induction h with
  | nil => rw [map_one]; exact .nil _
  | step _ e ih =>
    rw [map_mul]
    refine .step ih ⟨?_,?_⟩
    · simpa only [map_mul, LoopPair.map] using congrArg ρ e.1
    · simpa only [map_mul, LoopPair.map] using congrArg ρ e.2

theorem no_closed_turn {T : Mat9} (h : TowerPath baseLoops baseLoops T) :
    reduce T ≠ turn ∧ reduce T ≠ turn^2 :=
  no_family_lift T h.intertwines.1 h.intertwines.2

/-- The endpoints need only agree after projection to level nine. -/
theorem no_projected_turn (h : TowerPath u v M) (ρ : R →* Mat9)
    (hu : u.map ρ = baseLoops) (hv : v.map ρ = baseLoops) :
    reduce (ρ M) ≠ turn ∧ reduce (ρ M) ≠ turn^2 := by
  have g := h.map ρ
  rw [hu, hv] at g
  exact g.no_closed_turn

/-- Return using a specified identification of the final fiber. Its
inverse intertwines in the opposite direction. -/
theorem close_using (h : TowerPath u v M) (e : IntertwinesPair u v N)
    {D : R} (hl : D*N = 1) (hr : N*D = 1) : TowerPath u u (D*M) := by
  refine .step h ⟨?_,?_⟩
  · calc
      _ = D * (v.first * N) * D := by rw [mul_assoc D, mul_assoc, hr, mul_one]
      _ = _ := by rw [← e.1, ← mul_assoc, hl, one_mul]
  · calc
      _ = D * (v.second * N) * D := by rw [mul_assoc D, mul_assoc, hr, mul_one]
      _ = _ := by rw [← e.2, ← mul_assoc, hl, one_mul]

/-- Any moving-fiber path differs from the chosen identification by a
scalar modulo three. This does not assert the existence of such a path. -/
theorem moving_scalar {w : LoopPair Mat9} {T C D : Mat9}
    (h : TowerPath baseLoops w T) (e : IntertwinesPair baseLoops w C)
    (hl : D*C = 1) (hr : C*D = 1) :
    ∃ a : ZMod 3, reduce T = reduce C * !![a,0;0,a] := by
  have g := (h.close_using e hl hr).intertwines
  obtain ⟨a,ha⟩ := reduction_scalar (D*T) g.1 g.2
  refine ⟨a, ?_⟩
  rw [← ha]
  unfold reduce
  rw [← Matrix.map_mul, ← mul_assoc, hr, one_mul]

/-- If the base change has order three, reverse r steps by 2r steps.
The assertion concerns the corrected return, not the open path T. -/
theorem untwist {w : LoopPair Mat9} {T A : Mat9} (r : ℕ)
    (h : TowerPath baseLoops w T) (hA : A^3 = 1)
    (e : IntertwinesPair baseLoops w (A^r)) :
    reduce (A^(2*r)*T) ≠ turn ∧ reduce (A^(2*r)*T) ≠ turn^2 := by
  have hl : A^(2*r) * A^r = 1 := by
    rw [← pow_add, show 2*r+r = 3*r by omega, pow_mul, hA, one_pow]
  have hr : A^r * A^(2*r) = 1 := by rw [pow_mul_comm, hl]
  exact (h.close_using e hl hr).no_closed_turn

/-- In the modular frame, the only nonscalar contribution to a moving
path comes from the prescribed action of the base change. -/
theorem moving_power {w : LoopPair Mat9} {T A : Mat9} (r : ℕ)
    (h : TowerPath baseLoops w T) (hA : A^3 = 1) (ht : reduce A = turn)
    (e : IntertwinesPair baseLoops w (A^r)) :
    ∃ a : ZMod 3, reduce T = turn^r * !![a,0;0,a] := by
  have hl : A^(2*r) * A^r = 1 := by
    rw [← pow_add, show 2*r+r = 3*r by omega, pow_mul, hA, one_pow]
  have hr : A^r * A^(2*r) = 1 := by rw [pow_mul_comm, hl]
  have ht' : reduce (A^r) = turn^r := by
    change down.mapMatrix (A^r) = turn^r
    rw [map_pow, ← ht]
    rfl
  simpa only [ht'] using h.moving_scalar e hl hr

end TowerPath
end CompactDualSpectrum.GridComparison.P256.Hesse

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.TowerPath.intertwines
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.TowerPath.append
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.TowerPath.map
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.TowerPath.no_closed_turn
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.TowerPath.no_projected_turn
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.TowerPath.close_using
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.TowerPath.moving_scalar
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.TowerPath.untwist
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.TowerPath.moving_power
