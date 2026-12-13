import PrimeThreeFixed
import PrimeThreeCycle
import PrimeThreeDescent

/-!
# Free coordinates over the compact harmonic field

An arbitrary matrix over the complex numbers is allowed for each scalar.
No conic, diagonal form, or other relation between coordinates is assumed.
The only arithmetic hypothesis is on the output of the encoder.
-/

namespace CompactDualSpectrum.Three

open CompactDualSpectrum.Direct (H)
open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Transport (basePoint finite_curve)
local instance : Fact pR.Prime := ⟨p256_field_prime⟩
local instance : Finite P256.E.Point := finite_curve

variable {d : ℕ} {A : Type*}

/-- Repeated exact action on one encoded point. -/
theorem exact_iterate {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (v : A → V) (f : A → A) (T : Module.End K V)
    (h : ∀ x, T (v x) = v (f x)) (n : ℕ) (x : A) :
    (T^n) (v x) = v (f^[n] x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, h, Function.iterate_succ_apply']

/-- An exact 16-cycle is incompatible with three independent coordinates. -/
theorem linear_bound (v : A → Fin d → ℂ) (hv : ∀ x j, v x j ∈ H)
    (hi : Function.Injective v) (f : A → A) (x : A) (h16 : f^[16] x = x)
    (h8 : f^[8] x ≠ x) (T : Module.End ℂ (Fin d → ℂ)) (step : ∀ P, T (v P) = v (f P)) :
    4 ≤ d := by
  let w : A → Fin d → H := fun P j => ⟨v P j,hv P j⟩
  obtain ⟨B,hb⟩ := descend_exact H w f T step
  have ret := exact_iterate w f B hb 16 x
  rw [h16] at ret
  have move : (B^8) (w x) ≠ w x := by
    rw [exact_iterate w f B hb]
    exact fun he => h8 (hi (congrArg (embed H) he))
  simpa only [Module.finrank_pi, Fintype.card_fin] using sixteen_dimension B _ ret move

/-- Iterate the action with a fresh homogeneous scale at every point. -/
theorem scale_iterate {K : Type*} [Field K] (w : A → Fin d → K) (f : A → A)
    (B : Module.End K (Fin d → K))
    (step : ∀ P, ∃ s : K, s ≠ 0 ∧ B (w P) = s • w (f P)) (n : ℕ) (x : A) :
    ∃ s : K, s ≠ 0 ∧ (B^n) (w x) = s • w (f^[n] x) := by
  induction n with
  | zero => exact ⟨1,one_ne_zero,by simp⟩
  | succ n ih =>
    obtain ⟨c,hc,h⟩ := ih
    obtain ⟨s,hs,he⟩ := step (f^[n] x)
    refine ⟨c*s,mul_ne_zero hc hs,?_⟩
    rw [pow_succ', Module.End.mul_apply, h, map_smul, he, smul_smul,
      Function.iterate_succ_apply']

/-- Recover a cycle and a fixed line over the coordinate field, even when
the original complex matrix has coefficients outside that field. -/
theorem descended_cycle [Finite A] (K : Subfield ℂ)
    (v : A → Fin d → ℂ) (hv : ∀ x j, v x j ∈ K)
    (hn : ∀ x, v x ≠ 0)
    (sep : ∀ x y (a : ℂ), a ≠ 0 → v x = a • v y → x = y)
    (f : A → A) (o : A) (ho : f o = o)
    (x : A) (n m : ℕ) (hret : f^[n] x = x) (hmove : f^[m] x ≠ x)
    (T : Module.End ℂ (Fin d → ℂ))
    (step : ∀ P, ∃ s : ℂ, s ≠ 0 ∧ T (v P) = s • v (f P)) :
    ∃ (B : Module.End K (Fin d → K)) (y : Fin d → K) (c : K),
      c ≠ 0 ∧ (B^n) y = c • y ∧ (∀ a : K, (B^m) y ≠ a • y) ∧
      ∃ (u : Fin d → K) (a : K), u ≠ 0 ∧ a ≠ 0 ∧ B u = a • u := by
  let w : A → Fin d → K := fun P j => ⟨v P j,hv P j⟩
  obtain ⟨B,hb⟩ := descend K w f T step
  obtain ⟨c,hc,hr⟩ := scale_iterate w f B hb n x
  rw [hret] at hr
  obtain ⟨t,ht,ht'⟩ := scale_iterate w f B hb m x
  have move (a : K) : (B^m) (w x) ≠ a • w x := by
    intro he
    have hw : w (f^[m] x) = (t⁻¹ * a) • w x := by
      rw [mul_smul, ← he, ht', inv_smul_smul₀ ht]
    have h' : v (f^[m] x) = (↑(t⁻¹ * a) : ℂ) • v x := congrArg (embed K) hw
    have hne : (↑(t⁻¹ * a) : ℂ) ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at h'
      exact hn _ h'
    exact hmove (sep _ _ _ hne h')
  obtain ⟨a,ha,hfix⟩ := hb o
  rw [ho] at hfix
  refine ⟨B, w x, c, hc, hr, move, w o, a, ?_, ha, hfix⟩
  intro hz
  exact hn o (congrArg (embed K) hz)

/-- The fixed point of the scalar action costs an extra homogeneous coordinate. -/
theorem projective_bound [Finite A] (v : A → Fin d → ℂ) (hv : ∀ x j, v x j ∈ H)
    (hn : ∀ x, v x ≠ 0)
    (sep : ∀ x y (a : ℂ), a ≠ 0 → v x = a • v y → x = y)
    (f : A → A) (o : A) (ho : f o = o)
    (x : A) (h16 : f^[16] x = x) (h8 : f^[8] x ≠ x)
    (T : Module.End ℂ (Fin d → ℂ))
    (step : ∀ P, ∃ s : ℂ, s ≠ 0 ∧ T (v P) = s • v (f P)) :
    5 ≤ d := by
  obtain ⟨B,y,c,hc,hr,hm,u,a,hu,ha,hfix⟩ :=
    descended_cycle H v hv hn sep f o ho x 16 8 h16 h8 T step
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    projective_fixed_dimension B y c hc hr hm u hu a ha hfix

/-- A single affine step suffices. A fixed point of f absorbs the translation. -/
theorem affine_bound (v : A → Fin d → ℂ) (hv : ∀ x j, v x j ∈ H)
    (hi : Function.Injective v) (f : A → A) (o : A) (ho : f o = o)
    (x : A) (h16 : f^[16] x = x) (h8 : f^[8] x ≠ x)
    (T : Module.End ℂ (Fin d → ℂ)) (b : Fin d → ℂ)
    (step : ∀ P, T (v P) + b = v (f P)) : 4 ≤ d := by
  let u (P : A) := v P - v o
  have hu (P : A) (j : Fin d) : u P j ∈ H := H.sub_mem (hv P j) (hv o j)
  have hu' : Function.Injective u := fun _ _ he => hi (sub_left_inj.mp he)
  apply linear_bound u hu hu' f x h16 h8 T
  intro P
  change T (v P - v o) = v (f P) - v o
  rw [map_sub]
  calc
    _ = (T (v P) + b) - (T (v o) + b) := (add_sub_add_right_eq_sub _ _ _).symm
    _ = _ := by rw [step P, step o, ho]

/-- One affine map per nonzero scalar. No compatibility between maps is imposed. -/
def AffineScalars (v : P256.E.Point → Fin d → ℂ) : Prop :=
  ∀ k : ℕ, (k : ZMod nR) ≠ 0 → ∃ (T : Module.End ℂ (Fin d → ℂ)) (b : Fin d → ℂ),
    ∀ P, T (v P) + b = v (k • P)

/-- One arbitrary complex matrix per scalar and one nonzero scale per point. -/
def ProjectiveScalars (v : P256.E.Point → Fin d → ℂ) : Prop :=
  ∀ k : ℕ, (k : ZMod nR) ≠ 0 → ∃ T : Module.End ℂ (Fin d → ℂ),
    ∀ P, ∃ s : ℂ, s ≠ 0 ∧ T (v P) = s • v (k • P)

theorem affine_scalar_min (v : P256.E.Point → Fin d → ℂ) (hv : ∀ P j, v P j ∈ H)
    (hi : Function.Injective v) (acts : AffineScalars v) : 4 ≤ d := by
  obtain ⟨k,hk,h16,h8⟩ := sixteen_scalar
  obtain ⟨T,b,h⟩ := acts k hk
  exact affine_bound v hv hi (fun P => k • P) 0 (nsmul_zero k) basePoint h16 h8 T b h

theorem projective_scalar_min (v : P256.E.Point → Fin d → ℂ) (hv : ∀ P j, v P j ∈ H)
    (hn : ∀ P, v P ≠ 0) (sep : ∀ P Q (a : ℂ), a ≠ 0 → v P = a • v Q → P = Q)
    (acts : ProjectiveScalars v) : 5 ≤ d := by
  obtain ⟨k,hk,h16,h8⟩ := sixteen_scalar
  obtain ⟨T,h⟩ := acts k hk
  exact projective_bound v hv hn sep (fun P => k • P) 0 (nsmul_zero k) basePoint h16 h8 T h

#print axioms scale_iterate
#print axioms descended_cycle
#print axioms linear_bound
#print axioms affine_bound
#print axioms projective_bound
#print axioms affine_scalar_min
#print axioms projective_scalar_min

end CompactDualSpectrum.Three
