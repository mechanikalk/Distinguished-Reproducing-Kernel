import NativePolarDensity

/-! A concrete completed scalar outside the Gaussian rationals.
Each nested rational interval omits one listed rational at its next step. -/
set_option genInjectivity false
set_option maxHeartbeats 2500000
namespace Concise.NativeIncidenceDiagram
open NativeCauchyScalars (Sequence Cauchy embed ofSequence)
open NativeCauchyScalarCompleteness (radius radius_small)
open NativeGaussianRational (ofRat norm)
open NativeUniquePairCodecs.Tokens (pair index encode decode decode_encode)
namespace PolarDiagonal

private def triple := pair index (pair index index)

private def listed (n : Nat) : Rat :=
  match decode triple n with
  | some (p,q,d) => (((p : Int)-(q : Int) : Int) : Rat)*(d : Rat)⁻¹
  | none => 0

private theorem listed_all (x : Rat) : ∃ n, listed n=x := by
  refine ⟨encode triple (x.num.toNat,(-x.num).toNat,x.den),?_⟩
  unfold listed
  rw [decode_encode]
  have he : (x.num.toNat : Int)-((-x.num).toNat : Int)=x.num := by omega
  change (((x.num.toNat : Int)-((-x.num).toNat : Int) : Int) : Rat)*(x.den : Rat)⁻¹=x
  rw [he]
  exact NativeGaussianFractionPresentation.numerator_denominator x

private def bounds : Nat → Rat × Rat
  | 0 => (0,1)
  | n+1 =>
    let (l,r) := bounds n
    if listed n ≤ (l+r)/2 then ((l+3*r)/4,r) else (l,(3*l+r)/4)

private def lo (n : Nat) := (bounds n).1
private def hi (n : Nat) := (bounds n).2

private theorem step (n : Nat) (h : lo n < hi n) :
    lo n ≤ lo (n+1) ∧ hi (n+1) ≤ hi n ∧ lo (n+1)<hi (n+1) ∧
    4*(hi (n+1)-lo (n+1))=hi n-lo n ∧
    (listed n < lo (n+1) ∨ hi (n+1) < listed n) := by
  unfold lo hi at h ⊢
  rw [bounds]
  cases he : bounds n with
  | mk l r =>
    rw [he] at h
    dsimp only at h ⊢
    split <;> dsimp only <;> grind

private theorem positive (n : Nat) : lo n < hi n := by
  induction n with
  | zero => exact (show (0 : Rat)<1 by decide)
  | succ n h => exact (step n h).2.2.1

private theorem nested {n m : Nat} (h : n≤m) : lo n≤lo m ∧ hi m≤hi n := by
  induction h with
  | refl => exact ⟨Rat.le_refl,Rat.le_refl⟩
  | @step m _ ih =>
    have s := step m (positive m)
    exact ⟨Rat.le_trans ih.1 s.1,Rat.le_trans s.2.1 ih.2⟩

private theorem narrow (n : Nat) : hi n-lo n ≤ radius n := by
  have hn : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  suffices hs : (hi n-lo n)*((n : Rat)+1) ≤ 1 by
    have ht : ¬ 1/((n : Rat)+1) < hi n-lo n :=
      fun h => by have hl := (Rat.div_lt_iff (show (0 : Rat)<(n : Rat)+1 by grind)).mp h; grind
    unfold radius
    grind
  clear hn
  induction n with
  | zero => exact (show ((1 : Rat)-0)*(0+1) ≤ 1 by grind)
  | succ n ih =>
    have hs := (step n (positive n)).2.2.2.1
    have hp := positive (n+1)
    have hn : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
    rw [← hs] at ih
    apply Rat.le_trans _ ih
    rw [Rat.mul_assoc,Rat.mul_comm 4,Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)

private theorem cauchy : Cauchy (fun n => ofRat (lo n)) := by
  intro ε he
  obtain ⟨N,hN⟩ := radius_small ε he
  refine ⟨N,fun m n hm hn => ?_⟩
  have h₁ := nested hm
  have h₂ := nested hn
  have h₃ := positive m
  have h₄ := positive n
  have h₅ := nested (Nat.zero_le N)
  have h₆ := narrow N
  have h₇ := hN N (Nat.le_refl _)
  have hz : lo 0=0 := rfl
  have ho : hi 0=1 := rfl
  have hab : 0 ≤ (hi N-lo N-(lo m-lo n))*(hi N-lo N+(lo m-lo n)) :=
    Rat.mul_nonneg (by grind) (by grind)
  have hw : 0 ≤ (hi N-lo N)*(1-(hi N-lo N)) := Rat.mul_nonneg (by grind) (by grind)
  change (lo m+ -lo n)*(lo m+ -lo n)+((0 : Rat)+ -0)*(0+ -0) < ε
  grind

private def approximants : Sequence := ⟨fun n => ofRat (lo n),cauchy⟩

private theorem omitted (x : Rat) :
    ∃ δ : Rat, 0<δ ∧ ∃ N, ∀ n, N≤n → δ≤lo n-x ∨ δ≤x-lo n := by
  obtain ⟨k,rfl⟩ := listed_all x
  rcases (step k (positive k)).2.2.2.2 with hl|hr
  · exact ⟨lo (k+1)-listed k,by grind,k+1,fun n hn =>
      .inl (by have hh := (nested hn).1; grind)⟩
  · exact ⟨listed k-hi (k+1),by grind,k+1,fun n hn =>
      .inr (by have hh := (nested hn).2; have h := positive n; grind)⟩

end PolarDiagonal
open PolarDiagonal

theorem outside_gaussians :
    ∃ x : NativeCompletedScalarAlgebra.Scalar, ∀ a : NativeGaussianRational.Scalar, x≠embed a := by
  refine ⟨ofSequence approximants,fun a h => ?_⟩
  have he := (NativeCauchyScalars.ofSequence_eq_iff approximants
    (NativeCauchyScalars.sequenceConstant a)).mp h
  obtain ⟨δ,hd,N,hN⟩ := omitted a.re
  obtain ⟨M,hM⟩ := he (δ*δ) (Rat.mul_pos hd hd)
  let n := M+N
  have hn := hM n (Nat.le_add_right _ _)
  change (lo n+ -a.re)*(lo n+ -a.re)+(0+ -a.im)*(0+ -a.im) < δ*δ at hn
  have hi := NativeGaussianRational.square_nonneg (0-a.im)
  rcases hN n (Nat.le_add_left _ _) with h₁|h₂
  · have hq := Rat.mul_nonneg (show 0≤lo n-a.re-δ by grind) (show 0≤lo n-a.re+δ by grind)
    grind
  · have hq := Rat.mul_nonneg (show 0≤a.re-lo n-δ by grind) (show 0≤a.re-lo n+δ by grind)
    grind

#print axioms outside_gaussians
end Concise.NativeIncidenceDiagram
