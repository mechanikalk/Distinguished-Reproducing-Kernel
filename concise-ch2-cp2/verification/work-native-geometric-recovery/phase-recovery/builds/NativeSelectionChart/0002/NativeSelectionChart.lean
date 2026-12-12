import NativeCompletedScalarAlgebra
import NativeCompletedDatumBridge

/-! The variable-dimensional kernel and its chart on the Gaussian Cauchy field.
A strict bound has a rational margin on a representative of the self-overlap.
Small simultaneous probes are constructed for every pair of vectors. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeSelection
open NativeCompletedScalarAlgebra
open NativeCauchyScalars (Sequence ofSequence sequenceMul sequenceConstant embed)
open NativeGaussianRational (ofRat)

abbrev Vec (m : Nat) := Fin m → Scalar

def sum : (m : Nat) → Vec m → Scalar
  | 0, _ => 0
  | m+1, f => f 0 + sum m (fun i => f i.succ)

variable {m : Nat}
def overlap (x y : Vec m) : Scalar := sum m (fun i => x i * star (y i))
def smul (a : Scalar) (x : Vec m) : Vec m := fun i => a*x i
def zeroVec (m : Nat) : Vec m := fun _ => 0

theorem sum_zero (n : Nat) : sum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum,ih]; grind

theorem sum_mul (a : Scalar) (x : Vec m) :
    sum m (fun i => a*x i) = a*sum m x := by
  induction m with
  | zero => simp only [sum]; grind
  | succ n ih => rw [sum,sum,ih]; grind

theorem sum_add (x y : Vec m) :
    sum m (fun i => x i+y i) = sum m x+sum m y := by
  induction m with
  | zero => simp only [sum]; grind
  | succ n ih => rw [sum,sum,sum,ih]; grind

theorem sum_const (n : Nat) (a : Scalar) : sum n (fun _ => a)=(n : Scalar)*a := by
  induction n with
  | zero => change (0 : Scalar)=0*a; grind
  | succ n ih =>
    rw [sum,ih]
    have he : ((n+1 : Nat) : Scalar)=(n : Scalar)+1 := NativeCauchyScalars.natValue_succ n
    rw [he]; grind

theorem overlap_zero (x : Vec m) : overlap (zeroVec m) x=0 := by
  unfold overlap zeroVec
  rw [show (fun i => (0 : Scalar)*star (x i))=(fun _ => 0) from by funext; grind]
  exact sum_zero m

theorem overlap_scale (a b : Scalar) (x y : Vec m) :
    overlap (smul a x) (smul b y) = (a*star b)*overlap x y := by
  unfold overlap smul
  rw [← sum_mul]
  apply congrArg (sum m)
  funext i
  rw [star_mul]
  grind

def rat (q : Rat) : Scalar := embed (ofRat q)

theorem rat_add (p q : Rat) : rat (p+q)=rat p+rat q :=
  congrArg embed (NativeGaussianRational.ofRat_add p q)
theorem rat_mul (p q : Rat) : rat (p*q)=rat p*rat q :=
  congrArg embed (NativeGaussianRational.ofRat_mul p q)
theorem rat_one : rat 1=1 := rfl
theorem rat_star (q : Rat) : star (rat q)=rat q := by
  change embed (NativeGaussianRational.star (ofRat q))=embed (ofRat q)
  apply congrArg embed
  exact NativeGaussianRational.Scalar.ext rfl (show -(0:Rat)=0 by decide)
theorem rat_inj {p q : Rat} (h : rat p=rat q) : p=q :=
  congrArg NativeGaussianRational.Scalar.re (NativeCauchyScalars.embed_injective h)
theorem rat_pow (q : Rat) (n : Nat) : rat (q^n)=(rat q)^n := by
  induction n with
  | zero => rw [Rat.pow_zero,rat_one]; rfl
  | succ n ih => rw [Rat.pow_succ,rat_mul,ih]; rfl

def BelowOne (a : Scalar) : Prop :=
  ∃ f : Sequence, ofSequence f=a ∧ ∃ b : Rat, b<1 ∧
    ∃ N : Nat, ∀ n, N ≤ n → (f.values n).re ≤ b

def Chart (face : Bool) (x : Vec m) : Prop := face=true ∨ BelowOne (overlap x x)

theorem re_bound (a : Scalar) :
    ∃ B : Rat, 0<B ∧ ∃ f : Sequence, ofSequence f=a ∧ ∀ n, (f.values n).re ≤ B := by
  obtain ⟨f,hf⟩ := Quotient.exists_rep a
  obtain ⟨B,hB,h⟩ := NativeCauchyScalars.cauchy_bounded f.cauchy
  refine ⟨B+1, by grind, f, hf, fun n => ?_⟩
  have hb := h n
  unfold NativeGaussianRational.norm at hb
  have h1 := NativeGaussianRational.square_nonneg (f.values n).im
  have h2 := NativeGaussianRational.square_nonneg ((f.values n).re-1)
  grind only

theorem scaled_below (a : Scalar) (B t : Rat) (ht : 0<t) (htB : t*B<1)
    (h : ∃ f : Sequence, ofSequence f=a ∧ ∀ n, (f.values n).re ≤ B) :
    BelowOne (rat t*a) := by
  obtain ⟨f,rfl,hf⟩ := h
  refine ⟨sequenceMul (sequenceConstant (ofRat t)) f,rfl,t*B,htB,0,fun n _ => ?_⟩
  change t*(f.values n).re-0*(f.values n).im ≤ t*B
  have hm := Rat.mul_le_mul_of_nonneg_left (hf n) (Rat.le_of_lt ht)
  grind only

theorem small_pair (face : Bool) (x y : Vec m) :
    ∃ q : Rat, 0<q ∧ Chart face (smul (rat q) x) ∧ Chart face (smul (rat q) y) := by
  obtain ⟨B,hB,hx⟩ := re_bound (overlap x x)
  obtain ⟨C,hC,hy⟩ := re_bound (overlap y y)
  let q := (B+C+1)⁻¹
  have hd : 0<B+C+1 := by grind
  have hq : 0<q := Rat.inv_pos.mpr hd
  have hc : q*(B+C+1)=1 := by unfold q; grind
  have hqB := Rat.mul_pos hq hB
  have hqC := Rat.mul_pos hq hC
  have hq1 : q<1 := by grind only
  have hb := Rat.mul_lt_mul_of_pos_right hq1 hqB
  have hc' := Rat.mul_lt_mul_of_pos_right hq1 hqC
  refine ⟨q,hq,Or.inr ?_,Or.inr ?_⟩
  · rw [overlap_scale,rat_star,← rat_mul]
    exact scaled_below _ B _ (Rat.mul_pos hq hq) (by grind only) hx
  · rw [overlap_scale,rat_star,← rat_mul]
    exact scaled_below _ C _ (Rat.mul_pos hq hq) (by grind only) hy

def profile (face : Bool) (n : Nat) (a : Scalar) : Scalar :=
  if face then (1+a)^n else ((1-a)^n)⁻¹

def kernel (face : Bool) (x y : Vec m) : Scalar := profile face (m+1) (overlap x y)

theorem pow_gt_one (q : Rat) (hq : 1<q) (n : Nat) : 1<q^(n+1) := by
  induction n with
  | zero => rw [Rat.pow_succ,Rat.pow_zero]; grind
  | succ n ih =>
    rw [Rat.pow_succ]
    have ht := Rat.mul_lt_mul_of_pos_right ih (show 0<q by grind)
    grind only

theorem rat_probe_ne_one (q : Rat) (hq : 0<q) (n : Nat) :
    (1+rat (q*q))^(n+1) ≠ (1 : Scalar) := by
  intro h
  have he : rat ((1+q*q)^(n+1))=rat 1 := by rw [rat_pow,rat_add,rat_one,h]
  exact (Rat.ne_of_lt (pow_gt_one _ (by have := Rat.mul_pos hq hq; grind) n)) (rat_inj he).symm

end Concise.NativeSelection
