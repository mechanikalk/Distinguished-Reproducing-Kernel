import NativeHyperbolicFiniteLimits

/-! The actual scalar completion begins with Gaussian-rational sequences and
rational squared-norm Cauchy/equivalence predicates. No scalar law or completion
property is supplied by an abstract model interface. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeCauchyScalars
open NativeGaussianRational (Scalar norm norm_nonneg)
open NativeHyperbolicRemainderBounds (norm_zero norm_neg norm_mul norm_three_le)
open NativeHyperbolicFiniteLimits (norm_add_le)

abbrev Seq := Nat → Scalar

def Cauchy (f : Seq) : Prop :=
  ∀ epsilon : Rat, 0 < epsilon → ∃ N : Nat,
    ∀ m n : Nat, N ≤ m → N ≤ n → norm (f m-f n) < epsilon

def Equivalent (f g : Seq) : Prop :=
  ∀ epsilon : Rat, 0 < epsilon → ∃ N : Nat,
    ∀ n : Nat, N ≤ n → norm (f n-g n) < epsilon

def constant (a : Scalar) : Seq := fun _ => a

theorem norm_sub_self (a : Scalar) : norm (a-a) = 0 := by
  have h : a-a=0 := by grind
  rw [h,norm_zero]

theorem norm_sub_reverse (a b : Scalar) : norm (a-b) = norm (b-a) := by
  have h : a-b=-(b-a) := by grind
  rw [h,norm_neg]

theorem norm_sub_triangle (a b c : Scalar) :
    norm (a-c) ≤ 3*(norm (a-b)+norm (b-c)) := by
  have h : a-c=(a-b)+(b-c) := by grind
  rw [h]
  exact norm_add_le _ _

theorem constant_cauchy (a : Scalar) : Cauchy (constant a) := by
  intro epsilon he
  exact ⟨0,fun _ _ _ _ => by simpa only [constant,norm_sub_self] using he⟩

theorem equivalent_refl (f : Seq) : Equivalent f f := by
  intro epsilon he
  exact ⟨0,fun _ _ => by rw [norm_sub_self]; exact he⟩

theorem equivalent_symm {f g : Seq} (h : Equivalent f g) : Equivalent g f := by
  intro epsilon he
  obtain ⟨N,hN⟩ := h epsilon he
  exact ⟨N,fun n hn => by rw [norm_sub_reverse]; exact hN n hn⟩

theorem equivalent_trans {f g h : Seq} (hfg : Equivalent f g) (hgh : Equivalent g h) : Equivalent f h := by
  intro epsilon he
  have hd : 0 < epsilon/8 := by grind
  obtain ⟨N,hN⟩ := hfg (epsilon/8) hd
  obtain ⟨M,hM⟩ := hgh (epsilon/8) hd
  refine ⟨N+M,fun n hn => ?_⟩
  have hf := hN n (by omega)
  have hg := hM n (by omega)
  have ht := norm_sub_triangle (f n) (g n) (h n)
  grind

theorem equivalent_of_equal {f g : Seq} (h : f=g) : Equivalent f g := by
  subst g
  exact equivalent_refl f

theorem equivalent_of_eventually_equal {f g : Seq}
    (h : ∃ N : Nat, ∀ n, N ≤ n → f n = g n) : Equivalent f g := by
  obtain ⟨N,hN⟩ := h
  intro epsilon he
  refine ⟨N,fun n hn => ?_⟩
  rw [hN n hn,norm_sub_self]
  exact he

theorem constant_equivalent_iff (a b : Scalar) : Equivalent (constant a) (constant b) ↔ a=b := by
  constructor
  · intro h
    have hz : norm (a-b)=0 := by
      by_cases hz : norm (a-b)=0
      · exact hz
      · have hp : 0 < norm (a-b) := Rat.lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
        obtain ⟨N,hN⟩ := h (norm (a-b)) hp
        have hf := hN N (Nat.le_refl N)
        exact False.elim (Rat.lt_irrefl hf)
    have hzero : a-b=0 := (NativeGaussianRational.norm_eq_zero_iff _).mp hz
    grind
  · intro h
    subst b
    exact equivalent_refl _

theorem cauchy_of_equivalent {f g : Seq} (hf : Cauchy f) (hfg : Equivalent f g) : Cauchy g := by
  intro epsilon he
  have hd : 0 < epsilon/16 := by grind
  obtain ⟨N,hN⟩ := hf (epsilon/16) hd
  obtain ⟨M,hM⟩ := hfg (epsilon/16) hd
  refine ⟨N+M,fun m n hm hn => ?_⟩
  have hfm := hM m (by omega)
  have hfn := hM n (by omega)
  have hff := hN m n (by omega) (by omega)
  have hnorm := norm_three_le (g m-f m) (f m-f n) (f n-g n)
  rw [norm_sub_reverse (g m) (f m)] at hnorm
  have hx : g m-g n=(g m-f m)+(f m-f n)+(f n-g n) := by grind
  rw [hx]
  grind

/-- Every Cauchy sequence has a derived positive tail bound. -/
theorem cauchy_eventually_bounded {f : Seq} (hf : Cauchy f) :
    ∃ B : Rat, 0 < B ∧ ∃ N : Nat, ∀ n, N ≤ n → norm (f n) ≤ B := by
  obtain ⟨N,hN⟩ := hf 1 (by decide)
  refine ⟨3*(1+norm (f N)),?_,N,fun n hn => ?_⟩
  · have h := norm_nonneg (f N)
    grind
  · have h := hN n N hn (Nat.le_refl N)
    have ht := norm_add_le (f n-f N) (f N)
    have hx : f n-f N+f N=f n := by grind
    rw [hx] at ht
    grind

def prefixBound (f : Seq) : Nat → Rat
  | 0 => 1
  | n+1 => prefixBound f n + norm (f n)

theorem prefixBound_positive (f : Seq) (n : Nat) : 0 < prefixBound f n := by
  induction n with
  | zero => change (0 : Rat)<1; decide
  | succ n ih =>
    have h := norm_nonneg (f n)
    rw [prefixBound]
    grind

theorem norm_le_prefixBound (f : Seq) {n i : Nat} (hi : i<n) : norm (f i) ≤ prefixBound f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [prefixBound]
    by_cases hin : i<n
    · have h := ih hin
      have hz := norm_nonneg (f n)
      grind
    · have he : i=n := by omega
      subst i
      have h := prefixBound_positive f n
      grind

/-- The tail bound and the actual finite prefix give a bound at every index. -/
theorem cauchy_bounded {f : Seq} (hf : Cauchy f) :
    ∃ B : Rat, 0 < B ∧ ∀ n, norm (f n) ≤ B := by
  obtain ⟨B,hB,N,hN⟩ := cauchy_eventually_bounded hf
  refine ⟨B+prefixBound f N,?_,fun n => ?_⟩
  · have h := prefixBound_positive f N
    grind
  · by_cases hn : N ≤ n
    · have h := hN n hn
      have hp := prefixBound_positive f N
      grind
    · have h := norm_le_prefixBound f (show n<N by omega)
      grind

end Concise.NativeCauchyScalars
