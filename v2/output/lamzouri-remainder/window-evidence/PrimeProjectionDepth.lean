import PrimeFiniteDegreeFloor
import PrimeProjectionSizeFloor

/-!
# Lower bounds for evaluating a finite rotation by additions

The model charges one unit of depth for a binary group addition, including
a doubling. It grants arbitrary input-independent constants and free
negation, fan-out, and reordering. Each fixed output path is a function
of the variable input. No numerical eigenvalue is needed.
-/

namespace CompactDualSpectrum.GridComparison.P256

/-- The small signed representatives are excluded simultaneously. -/
theorem finite_scalar_size (r : ℤ)
    (hr : (r : ZMod nR)^2 + (r : ZMod nR) + 1 = 0) :
    2^128 < |r| := by
  by_contra! h
  have hsq := pow_le_pow_left₀ (abs_nonneg r) h 2
  rw [sq_abs] at hsq
  have hu := (le_abs_self r).trans h
  have hl := scalar_cyclotomic_floor r hr
  have hn : ((2 : ℤ)^128)^2 + 2^128 + 1 < 4*(nR:ℤ) := by decide +kernel
  omega

variable {A : Type*} [AddCommGroup A]

/-- Upper bound on the depth of a single output from a circuit of additions.
A program with shared subexpressions can be unfolded without increasing depth. -/
inductive AddDepth : (A → A) → ℕ → Prop
  | input : AddDepth (fun x => x) 0
  | fixed (a : A) : AddDepth (fun _ => a) 0
  | negate {f : A → A} {d : ℕ} : AddDepth f d → AddDepth (fun x => -f x) d
  | pad {f : A → A} {d : ℕ} : AddDepth f d → AddDepth f (d+1)
  | sum {f g : A → A} {d : ℕ} : AddDepth f d → AddDepth g d →
      AddDepth (fun x => f x + g x) (d+1)

/-- Constants affect the offset and have no effect on the bound for
the coefficient of the variable point. -/
theorem AddDepth.affine {f : A → A} {d : ℕ} (h : AddDepth f d) :
    ∃ (r : ℤ) (a : A), |r| ≤ 2^d ∧ ∀ x, f x = r • x + a := by
  induction h with
  | input => exact ⟨1, 0, by decide, by simp⟩
  | fixed a => exact ⟨0, a, by decide, by simp⟩
  | negate _ ih =>
    obtain ⟨r,a,hr,hf⟩ := ih
    refine ⟨-r,-a,by rwa [abs_neg],fun x => ?_⟩
    dsimp only
    rw [hf, neg_smul, neg_add]
  | pad _ ih =>
    obtain ⟨r,a,hr,hf⟩ := ih
    refine ⟨r,a,?_,hf⟩
    rw [pow_succ]
    have := abs_nonneg r
    omega
  | sum _ _ ih ih' =>
    obtain ⟨r,a,hr,hf⟩ := ih
    obtain ⟨s,b,hs,hg⟩ := ih'
    refine ⟨r+s,a+b,?_,fun x => ?_⟩
    · rw [pow_succ]
      have := abs_add_le r s
      omega
    · dsimp only
      rw [hf, hg, add_smul]
      abel

/-- A single path that agrees with an order-three scalar on even two
inputs whose difference has order n must have depth at least 129. -/
theorem two_inputs_depth {f : A → A} {d : ℕ} (h : AddDepth f d)
    {x y : A} (ho : addOrderOf (x-y) = nR)
    {r : ℤ} (hr : (r : ZMod nR)^2 + (r : ZMod nR) + 1 = 0)
    (hx : f x = r • x) (hy : f y = r • y) : 129 ≤ d := by
  obtain ⟨s,a,hs,he⟩ := h.affine
  have hz : (s-r) • (x-y) = 0 := by
    rw [sub_smul, smul_sub, smul_sub, ← hx, ← hy, he, he]
    abel
  have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hz
  rw [ho, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero] at hd
  have hl := finite_scalar_size s (by rw [hd]; exact hr)
  by_contra! hu
  have hpow : (2:ℤ)^d ≤ 2^128 :=
    pow_le_pow_right₀ (by decide) (by omega)
  exact hl.not_ge (hs.trans hpow)

/-- The classification on the finite Jacobian forces the same lower
bound for every projection, independent of its weights or lift. -/
theorem all_projection_depths {J B : Type*} [AddCommGroup J] [AddCommGroup B]
    {H : JacobianPairing J A} (C : H.Companion B)
    (hn : nR.Prime) (hc : Nat.card A = nR)
    (he : Even (Nat.card B)) (hh : ((Nat.card B:ℤ) - ((pR:ℤ)+1))^2 ≤ 4*(pR:ℤ))
    (G : A) (hord : addOrderOf G = nR) (hG : ∀ x : A, ∃ a : ℤ, x = a • G)
    (q : J →+ A) (hq : Function.Surjective q) (f : A → A)
    (hf : ∀ z, q (H.R z) = f (q z)) {d : ℕ} (h : AddDepth f d) : 129 ≤ d := by
  obtain ⟨_,_,r,_,_,_,hr,hs⟩ := classify_finite_descent C hn hc he hh G hord hG q hq f hf
  exact two_inputs_depth h (x := G) (y := 0) (by rwa [sub_zero]) hr (hs _) (hs _)

/-- A shallow path agrees on at most one input. An input-dependent choice
among such paths therefore requires at least as many paths as inputs. -/
theorem paths_injective {I : Type*} {d : ℕ} (hn : nR.Prime) (hc : Nat.card A = nR)
    (hd : d < 129) (paths : I → A → A) (h : ∀ i, AddDepth (paths i) d)
    {r : ℤ} (hr : (r : ZMod nR)^2 + (r : ZMod nR) + 1 = 0)
    {S : Set A} (choice : S → I)
    (hok : ∀ x : S, paths (choice x) x = r • (x : A)) :
    Function.Injective choice := by
  letI : Fact nR.Prime := ⟨hn⟩
  intro x y he
  by_contra hne
  have ho : addOrderOf ((x:A) - (y:A)) = nR :=
    addOrderOf_eq_prime (by rw [← hc]; exact card_nsmul_eq_zero')
      (sub_ne_zero.mpr (fun hxy => hne (Subtype.ext hxy)))
  exact hd.not_ge (two_inputs_depth (h (choice y)) ho hr (by rw [← he]; exact hok x) (hok y))

end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.finite_scalar_size
#print axioms CompactDualSpectrum.GridComparison.P256.AddDepth.affine
#print axioms CompactDualSpectrum.GridComparison.P256.two_inputs_depth
#print axioms CompactDualSpectrum.GridComparison.P256.all_projection_depths
#print axioms CompactDualSpectrum.GridComparison.P256.paths_injective
