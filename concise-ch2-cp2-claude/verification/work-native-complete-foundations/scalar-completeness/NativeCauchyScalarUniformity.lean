import NativeCauchyScalarQuotient

/-! A separated rational uniform structure on the actual Cauchy quotient.
Closeness is defined using witnesses representing the two classes, so it is
intrinsic to those classes. Changing representatives is controlled by a proved
constant-factor estimate. No metric value, limit or completeness is assumed. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeCauchyScalarCompleteness
open NativeGaussianRational (Scalar norm)
open NativeCauchyScalars

/-- An eventual squared-norm bound witnessed by representatives of the classes.
The numerical radius is a uniform-neighborhood parameter, not a claimed metric. -/
def Close (x y : CompletedScalar) (epsilon : Rat) : Prop :=
  ∃ a b : Sequence, ofSequence a=x ∧ ofSequence b=y ∧
    ∃ N : Nat, ∀ n : Nat, N ≤ n → norm (a.values n-b.values n) < epsilon

def ClassCauchy (f : Nat → CompletedScalar) : Prop :=
  ∀ epsilon : Rat, 0 < epsilon → ∃ N : Nat,
    ∀ m n : Nat, N ≤ m → N ≤ n → Close (f m) (f n) epsilon

def Converges (f : Nat → CompletedScalar) (x : CompletedScalar) : Prop :=
  ∀ epsilon : Rat, 0 < epsilon → ∃ N : Nat,
    ∀ n : Nat, N ≤ n → Close (f n) x epsilon

theorem norm_sub_chain (a b c d : Scalar) :
    norm (a-d) ≤ 3*(norm (a-b)+norm (b-c)+norm (c-d)) := by
  have he : a-d=(a-b)+(b-c)+(c-d) := by grind
  rw [he]
  exact NativeHyperbolicRemainderBounds.norm_three_le _ _ _

theorem close_of_representatives (a b : Sequence) (epsilon : Rat)
    (h : ∃ N : Nat, ∀ n : Nat, N ≤ n → norm (a.values n-b.values n) < epsilon) :
    Close (ofSequence a) (ofSequence b) epsilon := ⟨a,b,rfl,rfl,h⟩

theorem close_refl (x : CompletedScalar) (epsilon : Rat) (he : 0 < epsilon) : Close x x epsilon := by
  obtain ⟨a,ha⟩ := Quotient.exists_rep x
  refine ⟨a,a,ha,ha,0,fun n _ => ?_⟩
  rw [norm_sub_self]
  exact he

theorem close_symm {x y : CompletedScalar} {epsilon : Rat} (h : Close x y epsilon) : Close y x epsilon := by
  obtain ⟨a,b,ha,hb,N,hN⟩ := h
  refine ⟨b,a,hb,ha,N,fun n hn => ?_⟩
  rw [norm_sub_reverse]
  exact hN n hn

theorem close_mono {x y : CompletedScalar} {epsilon eta : Rat}
    (h : Close x y epsilon) (he : epsilon ≤ eta) : Close x y eta := by
  obtain ⟨a,b,ha,hb,N,hN⟩ := h
  refine ⟨a,b,ha,hb,N,fun n hn => ?_⟩
  have ht := hN n hn
  grind only

/-- Transport any witness to fixed representatives, with controlled tolerance. -/
theorem close_representatives {a b : Sequence} {epsilon : Rat} (he : 0 < epsilon)
    (h : Close (ofSequence a) (ofSequence b) epsilon) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → norm (a.values n-b.values n) < 9*epsilon := by
  obtain ⟨c,d,hc,hd,N,hN⟩ := h
  have hac := (ofSequence_eq_iff a c).mp hc.symm
  have hdb := (ofSequence_eq_iff d b).mp hd
  obtain ⟨M,hM⟩ := hac epsilon he
  obtain ⟨L,hL⟩ := hdb epsilon he
  refine ⟨N+M+L,fun n hn => ?_⟩
  have h1 := hM n (by omega)
  have h2 := hN n (by omega)
  have h3 := hL n (by omega)
  have ht := norm_sub_chain (a.values n) (c.values n) (d.values n) (b.values n)
  grind

/-- A controlled triangle law; halving a radius is not assumed for squared norms. -/
theorem close_triangle {x y z : CompletedScalar} {epsilon : Rat} (he : 0 < epsilon)
    (hxy : Close x y epsilon) (hyz : Close y z epsilon) : Close x z (9*epsilon) := by
  obtain ⟨a,b,ha,hb,N,hN⟩ := hxy
  obtain ⟨c,d,hc,hd,M,hM⟩ := hyz
  have hbc := (ofSequence_eq_iff b c).mp (hb.trans hc.symm)
  obtain ⟨L,hL⟩ := hbc epsilon he
  refine ⟨a,d,ha,hd,N+M+L,fun n hn => ?_⟩
  have h1 := hN n (by omega)
  have h2 := hL n (by omega)
  have h3 := hM n (by omega)
  have ht := norm_sub_chain (a.values n) (b.values n) (c.values n) (d.values n)
  grind

theorem close_chain_three {w x y z : CompletedScalar} {epsilon : Rat} (he : 0 < epsilon)
    (hwx : Close w x epsilon) (hxy : Close x y epsilon) (hyz : Close y z epsilon) :
    Close w z (81*epsilon) := by
  have h := close_triangle he hwx hxy
  have h' := close_mono hyz (show epsilon ≤ 9*epsilon by grind)
  have h'' := close_triangle (show 0 < 9*epsilon by grind) h h'
  have hrad : 9*(9*epsilon)=81*epsilon := by grind
  rwa [hrad] at h''

theorem close_constants_bound {a b : Scalar} {epsilon : Rat} (he : 0 < epsilon)
    (h : Close (embed a) (embed b) epsilon) : norm (a-b) < 9*epsilon := by
  obtain ⟨N,hN⟩ := close_representatives (a := sequenceConstant a) (b := sequenceConstant b) he h
  exact hN N (Nat.le_refl N)

/-- The rational uniform structure separates distinct quotient classes. -/
theorem separated (x y : CompletedScalar)
    (h : ∀ epsilon : Rat, 0 < epsilon → Close x y epsilon) : x=y := by
  obtain ⟨a,ha⟩ := Quotient.exists_rep x
  obtain ⟨b,hb⟩ := Quotient.exists_rep y
  have hab : Equivalent a.values b.values := by
    intro epsilon he
    have hd : 0 < epsilon/10 := by grind
    have hh := h (epsilon/10) hd
    rw [← ha,← hb] at hh
    obtain ⟨N,hN⟩ := close_representatives hd hh
    refine ⟨N,fun n hn => ?_⟩
    have ht := hN n hn
    grind
  exact ha.symm.trans (((ofSequence_eq_iff a b).mpr hab).trans hb)

theorem embedding_dense (x : CompletedScalar) (epsilon : Rat) (he : 0 < epsilon) :
    ∃ a : Scalar, Close (embed a) x epsilon := by
  obtain ⟨f,hf⟩ := Quotient.exists_rep x
  obtain ⟨N,hN⟩ := f.cauchy epsilon he
  refine ⟨f.values N,sequenceConstant (f.values N),f,rfl,hf,N,fun n hn => ?_⟩
  exact hN N n (Nat.le_refl N) hn

/-- The original rational Cauchy representative converges to its quotient class. -/
theorem representative_converges (a : Sequence) : Converges (fun n => embed (a.values n)) (ofSequence a) := by
  intro epsilon he
  obtain ⟨N,hN⟩ := a.cauchy epsilon he
  refine ⟨N,fun n hn => ?_⟩
  exact ⟨sequenceConstant (a.values n),a,rfl,rfl,N,fun m hm => hN n m hn hm⟩

theorem limit_unique {f : Nat → CompletedScalar} {x y : CompletedScalar}
    (hx : Converges f x) (hy : Converges f y) : x=y := by
  apply separated
  intro epsilon he
  have hd : 0 < epsilon/10 := by grind
  obtain ⟨N,hN⟩ := hx (epsilon/10) hd
  obtain ⟨M,hM⟩ := hy (epsilon/10) hd
  have ht := close_triangle hd (close_symm (hN (N+M) (by omega))) (hM (N+M) (by omega))
  exact close_mono ht (by grind)

end Concise.NativeCauchyScalarCompleteness
