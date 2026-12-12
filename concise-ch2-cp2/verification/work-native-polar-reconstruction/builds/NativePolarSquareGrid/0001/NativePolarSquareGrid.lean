import NativePolarInside

/-! Rational square approximation by adjacent grid points. Only rational
inequalities and the Archimedean bound on rationals are used here. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram
open NativeCauchyScalarCompleteness (exists_nat_above)

private theorem grid_crossing (q d : Rat) (hq : 0≤q) (hd : 0<d) :
    ∃ r : Rat, 0≤r ∧ r*r≤q ∧ q<(r+d)*(r+d) := by
  obtain ⟨N,hN⟩ := exists_nat_above ((q+1)/d)
  have ht : q+1<(N : Rat)*d := (Rat.div_lt_iff hd).mp hN
  have hh : q<((N : Rat)*d)*((N : Rat)*d) := by
    have h := Rat.mul_nonneg (show 0≤(N : Rat)*d by grind only)
      (show 0≤(N : Rat)*d-1 by grind only)
    grind only
  clear hN ht
  induction N with
  | zero =>
    rw [show ((0 : Nat) : Rat)=0 from rfl] at hh
    grind only
  | succ n ih =>
    by_cases he : q<((n : Rat)*d)*((n : Rat)*d)
    · exact ih he
    rw [Rat.natCast_add,show ((1 : Nat) : Rat)=1 from rfl] at hh
    exact ⟨_,Rat.mul_nonneg (show 0≤(n : Rat) from Rat.natCast_nonneg) (Rat.le_of_lt hd),by grind only,
      by grind only⟩

theorem rational_square_below (q δ : Rat) (hq : 0≤q) (hδ : 0<δ) :
    ∃ r : Rat, 0≤r ∧ r*r≤q ∧ q<r*r+δ := by
  let d := δ/(2*q+3+δ)
  have hp : 0<2*q+3+δ := by grind only
  have hd : 0<d := Rat.mul_pos hδ (Rat.inv_pos.mpr hp)
  have he : d<1 := (Rat.div_lt_iff hp).mpr (by grind only)
  have hm : d*(2*q+3+δ)=δ := by unfold d; grind
  obtain ⟨r,hr,hl,hu⟩ := grid_crossing q d hq hd
  have hrq : r≤q+1 := by
    by_cases hs : r≤1
    · grind only
    · have h := Rat.mul_nonneg hr (show 0≤r-1 by grind only)
      grind only
  have hs := Rat.mul_lt_mul_of_pos_left (show 2*r+d<2*q+3+δ by grind only) hd
  exact ⟨r,hr,hl,by grind only⟩

open NativeGaussianRational (ofRat norm)
open NativeCauchyScalars (Cauchy Equivalent cauchy_of_equivalent)
open NativeCauchyScalarCompleteness (radius radius_small radius_positive)

private theorem root_estimate (u v ε : Rat) (hu : 0≤u) (hv : 0≤v) (he : 0<ε)
    (h : (u*u-v*v)*(u*u-v*v)<ε*ε) : (u-v)*(u-v)<ε := by
  have ht (a b : Rat) (ha : 0≤a) (hb : 0≤b) (hab : b≤a)
      (hh : (a*a-b*b)*(a*a-b*b)<ε*ε) : (a-b)*(a-b)<ε := by
    have hw := Rat.mul_nonneg hb (show 0≤a-b by grind only)
    by_cases hp : (a-b)*(a-b)<ε
    · exact hp
    · have h1 := Rat.mul_nonneg (show 0≤a*a-b*b-ε by grind only)
        (show 0≤a*a-b*b+ε by grind only)
      grind only
  rcases (show v≤u ∨ u≤v from Rat.le_total) with huv | huv
  · exact ht u v hu hv huv h
  · have hi := ht v u hv hu huv (by grind only)
    grind only

/-- Eventual nonnegativity suffices. The choices before the Cauchy
tail may be set to zero with no effect on the resulting square. -/
theorem rational_root_cauchy (q : Nat → Rat) (hc : Cauchy (fun n => ofRat (q n)))
    (hq : ∃ N : Nat, ∀ n, N≤n → 0≤q n) :
    ∃ r : Nat → Rat, (∀ n, 0≤r n) ∧ Cauchy (fun n => ofRat (r n)) ∧
      Equivalent (fun n => ofRat (q n)) (fun n => ofRat (r n*r n)) := by
  have witness (n : Nat) : ∃ r : Rat, 0≤r ∧ (0≤q n → r*r≤q n ∧ q n<r*r+radius n) := by
    by_cases h : 0≤q n
    · obtain ⟨r,hr,hh⟩ := rational_square_below (q n) _ h (radius_positive n)
      exact ⟨r,hr,fun _ => hh⟩
    · exact ⟨0,Rat.le_refl,fun hh => False.elim (h hh)⟩
  let r (n : Nat) := Classical.choose (witness n)
  have hr (n : Nat) : 0≤r n ∧ (0≤q n → r n*r n≤q n ∧ q n<r n*r n+radius n) :=
    Classical.choose_spec (witness n)
  have eq : Equivalent (fun n => ofRat (q n)) (fun n => ofRat (r n*r n)) := by
    intro ε he
    obtain ⟨N,hN⟩ := hq
    obtain ⟨M,hM⟩ := radius_small ε he
    obtain ⟨L,hL⟩ := radius_small 1 (by decide)
    refine ⟨N+M+L,fun n hn => ?_⟩
    have h₁ := hM n (by omega)
    have h₂ := hL n (by omega)
    obtain ⟨h₃,h₄⟩ := (hr n).2 (hN n (by omega))
    have h₅ := Rat.mul_nonneg (show 0≤q n-r n*r n by grind only)
      (show 0≤1-(q n-r n*r n) by grind only)
    rw [norm_rat_difference]
    grind only
  refine ⟨r,fun n => (hr n).1,?_,eq⟩
  intro ε he
  obtain ⟨N,hN⟩ := cauchy_of_equivalent hc eq (ε*ε) (Rat.mul_pos he he)
  refine ⟨N,fun m n hm hn => ?_⟩
  have h := hN m n hm hn
  rw [norm_rat_difference] at h ⊢
  exact root_estimate _ _ _ (hr m).1 (hr n).1 he h

#print axioms rational_square_below
#print axioms rational_root_cauchy
end Concise.NativeIncidenceDiagram
