import RHTracePivot

/- For a matrix A the intended p m is tr(A^(m+1)), and d m is the
   coefficient of degree m in det(I - zA). This file proves the consequences
   of the Newton identities independently of their matrix construction. -/
set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TraceClosure
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open TracePivot

variable {X : Type} {Q M D P : X → X → Prop} {e o f : X}
variable {w : rw_marked Q e o f M D P}

local infix:50 " ≐ " => TracePivot.eqv
local infixl:65 " +ᵣ " => TracePivot.add
local infixl:65 " -ᵣ " => TracePivot.sub
local infixl:70 " *ᵣ " => TracePivot.mul

noncomputable section

def numeral (w : rw_marked Q e o f M D P) : Nat → Scalar w :=
  Nat.rec (motive := fun _ => Scalar w) (zero w) (fun _ a => a +ᵣ unit w)

theorem numeral_counted (w : rw_marked Q e o f M D P) (m : Nat) :
    counted (numeral w m) :=
  Nat.rec (motive := fun n => counted (numeral w n))
    (count_zero w) (fun _ ih => (successor ih).1) m

theorem numeral_nonzero (w : rw_marked Q e o f M D P) (m : Nat) :
    ¬ numeral w (m+1) ≐ zero w :=
  (successor (numeral_counted w m)).2

/-- d m * p 0 + d (m-1) * p 1 + ... + d 0 * p m. -/
def convolution (d p : Nat → Scalar w) (m : Nat) : Scalar w :=
  Nat.rec (motive := fun _ => (Nat → Scalar w) → Scalar w)
    (fun q => d 0 *ᵣ q 0)
    (fun n recu q => d (n+1) *ᵣ q 0 +ᵣ recu (fun i => q (i+1))) m p

/-- All terms of the convolution preceding d 0 * p m. -/
def lower (d p : Nat → Scalar w) (m : Nat) : Scalar w :=
  Nat.rec (motive := fun _ => Scalar w) (zero w)
    (fun n _ => convolution (fun i => d (i+1)) p n) m

def newton (d p : Nat → Scalar w) : Prop :=
  ∀ m, numeral w (m+1) *ᵣ d (m+1) +ᵣ convolution d p m ≐ zero w

theorem convolution_split (d p : Nat → Scalar w) (m : Nat) :
    convolution d p m ≐ lower d p m +ᵣ d 0 *ᵣ p m := by
  induction m generalizing p with
  | zero => exact rev (az (d 0 *ᵣ p 0))
  | succ n ih =>
    have step : lower d p (n+1) ≐
        d (n+1) *ᵣ p 0 +ᵣ lower d (fun i => p (i+1)) n := by
      cases n with
      | zero => exact rev (za (d 1 *ᵣ p 0))
      | succ k => exact refl (lower d p (k+1+1))
    exact chain (ac (refl (d (n+1) *ᵣ p 0)) (ih (fun i => p (i+1))))
      (chain (rev (aa _ _ _)) (ac (rev step) (refl (d 0 *ᵣ p (n+1)))))

variable {d c p q : Nat → Scalar w} {N m : Nat}

theorem convolution_congr (hd : ∀ i, i ≤ m → d i ≐ c i)
    (hp : ∀ i, i ≤ m → p i ≐ q i) :
    convolution d p m ≐ convolution c q m := by
  induction m generalizing p q with
  | zero => exact mc (hd 0 (Nat.le_refl 0)) (hp 0 (Nat.le_refl 0))
  | succ n ih =>
    exact ac (mc (hd (n+1) (Nat.le_refl _)) (hp 0 (Nat.zero_le _)))
      (ih (p := fun i => p (i+1)) (q := fun i => q (i+1))
        (fun i hi => hd i (Nat.le.step hi))
        (fun i hi => hp (i+1) (Nat.succ_le_succ hi)))

theorem lower_congr (hd : ∀ i, i ≤ m → d i ≐ c i)
    (hp : ∀ i, i < m → p i ≐ q i) :
    lower d p m ≐ lower c q m := by
  cases m with
  | zero => exact refl (zero w)
  | succ n =>
    exact convolution_congr (m := n) (d := fun i => d (i+1)) (c := fun i => c (i+1))
      (p := p) (q := q) (fun i hi => hd (i+1) (Nat.succ_le_succ hi))
      (fun i hi => hp i (Nat.succ_le_succ hi))

theorem coefficient_identity (h : newton d p) (m : Nat) :
    zero w -ᵣ convolution d p m ≐ numeral w (m+1) *ᵣ d (m+1) :=
  diff.mpr (chain (acomm _ _) (h m))

/-- The sole denominator at step m is the recovered successor m+1. -/
theorem coefficient_solve (h : newton d p) (m : Nat) :
    ∃ b, b *ᵣ numeral w (m+1) ≐ unit w ∧
      d (m+1) ≐ b *ᵣ (zero w -ᵣ convolution d p m) := by
  obtain ⟨b,hb⟩ := inverse (numeral_nonzero w m)
  exact ⟨b,hb,rev (chain (mc (refl b) (coefficient_identity h m))
    (chain (rev (ma _ _ _)) (chain (mc hb (refl (d (m+1)))) (mu _))))⟩

theorem late_convolution (h : newton d p) (vanish : ∀ i, N < i → d i ≐ zero w)
    (hm : N ≤ m) : convolution d p m ≐ zero w := by
  have z := chain (mc (refl (numeral w (m+1))) (vanish (m+1) (Nat.succ_le_succ hm))) (zm _)
  exact chain (rev (az (convolution d p m))) (chain (ac (rev z) (refl _)) (h m))

/-- With normalized constant term the later traces require no division. -/
theorem trace_recurrence (h : newton d p) (h0 : d 0 ≐ unit w)
    (vanish : ∀ i, N < i → d i ≐ zero w) (hm : N ≤ m) :
    p m ≐ zero w -ᵣ lower d p m := by
  have split := chain (convolution_split d p m)
    (ac (refl (lower d p m)) (chain (mc h0 (refl (p m))) (mu _)))
  exact rev (diff.mpr (chain (rev split) (late_convolution h vanish hm)))

theorem from_earlier {H : Nat → Prop} (step : ∀ n, (∀ i, i < n → H i) → H n) :
    ∀ n, H n := by
  have all : ∀ n, ∀ i, i < n → H i := by
    intro n
    induction n with
    | zero => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
    | succ n ih =>
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | eq
      · exact ih i lt
      exact eq.symm ▸ step n ih
  exact fun n => step n (all n)

/-- Agreement through power N determines the coefficient rows. Cancellation
    is used only for successor indices no greater than N. -/
theorem coefficients_agree (h : newton d p) (g : newton c q)
    (h0 : d 0 ≐ unit w) (g0 : c 0 ≐ unit w)
    (hd : ∀ i, N < i → d i ≐ zero w) (hc : ∀ i, N < i → c i ≐ zero w)
    (first : ∀ i, i < N → p i ≐ q i) : ∀ i, d i ≐ c i := by
  apply from_earlier
  intro i ih
  cases i with
  | zero => exact chain h0 (rev g0)
  | succ m =>
    rcases Nat.lt_or_ge m N with lt | ge
    · have same : convolution d p m ≐ convolution c q m :=
        convolution_congr (fun i hi => ih i (Nat.succ_le_succ hi))
          (fun i hi => first i (Nat.lt_of_le_of_lt hi lt))
      exact mul_cancel (numeral_nonzero w m)
        (chain (rev (coefficient_identity h m))
          (chain (sc (refl (zero w)) same) (coefficient_identity g m)))
    exact chain (hd (m+1) (Nat.succ_le_succ ge)) (rev (hc (m+1) (Nat.succ_le_succ ge)))

/-- p 0 through p (N-1) determine every trace, including when N = 0. -/
theorem traces_agree (h : newton d p) (g : newton c q)
    (h0 : d 0 ≐ unit w) (g0 : c 0 ≐ unit w)
    (hd : ∀ i, N < i → d i ≐ zero w) (hc : ∀ i, N < i → c i ≐ zero w)
    (first : ∀ i, i < N → p i ≐ q i) : ∀ i, p i ≐ q i := by
  have same := coefficients_agree h g h0 g0 hd hc first
  apply from_earlier
  intro m ih
  rcases Nat.lt_or_ge m N with lt | ge
  · exact first m lt
  have low : lower d p m ≐ lower c q m := lower_congr (fun i _ => same i) ih
  exact chain (trace_recurrence h h0 hd ge)
    (chain (sc (refl (zero w)) low) (rev (trace_recurrence g g0 hc ge)))

end

#print axioms numeral
#print axioms numeral_counted
#print axioms numeral_nonzero
#print axioms convolution
#print axioms lower
#print axioms newton
#print axioms convolution_split
#print axioms convolution_congr
#print axioms lower_congr
#print axioms coefficient_identity
#print axioms coefficient_solve
#print axioms late_convolution
#print axioms trace_recurrence
#print axioms from_earlier
#print axioms coefficients_agree
#print axioms traces_agree

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TraceClosure
