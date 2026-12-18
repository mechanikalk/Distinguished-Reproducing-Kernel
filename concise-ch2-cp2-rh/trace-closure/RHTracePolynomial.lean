import RHTraceRecurrence

set_option autoImplicit false
set_option genInjectivity false

noncomputable section
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TraceClosure
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open TracePivot

variable {X : Type} {Q M D P : X → X → Prop} {e o f : X}
variable {w : rw_marked Q e o f M D P}

local infix:50 " ≐ " => TracePivot.eqv
local infixl:65 " +ᵣ " => TracePivot.add
local infixl:65 " -ᵣ " => TracePivot.sub
local infixl:70 " *ᵣ " => TracePivot.mul

/-- Integer polynomial syntax. The symbols stand for signed determinant
    coefficients D_i and power traces p_{i+1}. -/
inductive TraceExpr where
  | base0
  | base1
  | coeff (i : Nat)
  | power (i : Nat)
  | plus (a b : TraceExpr)
  | minus (a b : TraceExpr)
  | times (a b : TraceExpr)

def evalExpr (d p : Nat → Scalar w) : TraceExpr → Scalar w :=
  TraceExpr.rec (motive := fun _ => Scalar w) (zero w) (unit w) d p
    (fun _ _ a b => a +ᵣ b) (fun _ _ a b => a -ᵣ b) (fun _ _ a b => a *ᵣ b)

/-- At cutoff k we allow D_1 through D_k and the first k positive powers. -/
def inRange (k : Nat) : TraceExpr → Prop :=
  TraceExpr.rec (motive := fun _ => Prop) True True (fun i => 0 < i ∧ i ≤ k) (fun i => i < k)
    (fun _ _ a b => a ∧ b) (fun _ _ a b => a ∧ b) (fun _ _ a b => a ∧ b)

def digitExpr : Nat → TraceExpr :=
  Nat.rec (motive := fun _ => TraceExpr) .base0 (fun _ a => .plus a .base1)

def convExpr (m : Nat) (σ : Nat → Nat) : TraceExpr :=
  Nat.rec (motive := fun _ => (Nat → Nat) → TraceExpr)
    (fun t => .power (t 0))
    (fun n recu t => .plus (.times (.coeff (n+1)) (.power (t 0)))
      (recu (fun i => t (i+1)))) m σ

def newtonExpr (m : Nat) : TraceExpr :=
  .plus (.times (digitExpr (m+1)) (.coeff (m+1))) (convExpr m (fun i => i))

theorem digit_bound (k n : Nat) : inRange k (digitExpr n) := by
  induction n with
  | zero => exact True.intro
  | succ _ ih => exact And.intro ih True.intro

theorem digit_eval (d p : Nat → Scalar w) (n : Nat) :
    evalExpr d p (digitExpr n) ≐ numeral w n := by
  induction n with
  | zero => exact refl (zero w)
  | succ _ ih => exact ac ih (refl (unit w))

theorem conv_bound (k m : Nat) (σ : Nat → Nat) (h : m ≤ k)
    (b : ∀ i, i ≤ m → σ i < k) : inRange k (convExpr m σ) := by
  induction m generalizing σ with
  | zero => exact b 0 (Nat.le_refl _)
  | succ n ih =>
    exact And.intro (And.intro (And.intro (Nat.succ_pos n) h) (b 0 (Nat.zero_le _)))
      (ih (fun i => σ (i+1)) (Nat.le_of_succ_le h)
        (fun i hi => b (i+1) (Nat.succ_le_succ hi)))

theorem conv_eval (d p : Nat → Scalar w) (h0 : d 0 ≐ unit w) (m : Nat) (σ : Nat → Nat) :
    evalExpr d p (convExpr m σ) ≐ convolution d (fun i => p (σ i)) m := by
  induction m generalizing σ with
  | zero => exact rev (chain (mc h0 (refl (p (σ 0)))) (mu _))
  | succ n ih =>
    exact ac (refl (d (n+1) *ᵣ p (σ 0))) (ih (fun i => σ (i+1)))

/-- The (m+1)-st cleared equation uses integer operations only. -/
theorem polynomial_newton {d p : Nat → Scalar w} (h : newton d p) (h0 : d 0 ≐ unit w) (m : Nat) :
    inRange (m+1) (newtonExpr m) ∧ evalExpr d p (newtonExpr m) ≐ zero w := by
  have b := conv_bound (m+1) m (fun i => i) (Nat.le.step (Nat.le_refl _))
    (fun _ hi => Nat.succ_le_succ hi)
  exact ⟨And.intro (And.intro (digit_bound (m+1) (m+1)) (And.intro (Nat.succ_pos m) (Nat.le_refl (m+1)))) b,
    chain (ac (mc (digit_eval d p (m+1)) (refl (d (m+1))))
      (conv_eval d p h0 m (fun i => i))) (h m)⟩

/-- A single integer polynomial for each size and power works for all
    normalized Newton pairs of that size, including the empty matrix. -/
theorem polynomial_trace (w : rw_marked Q e o f M D P) (N m : Nat) :
    ∃ E, inRange N E ∧ ∀ d p : Nat → Scalar w, newton d p → d 0 ≐ unit w →
      (∀ i, N < i → d i ≐ zero w) → evalExpr d p E ≐ p m := by
  revert m
  apply from_earlier
  intro m ih
  rcases Nat.lt_or_ge m N with early|late
  · exact ⟨.power m,early,fun _ p _ _ _ => refl (p m)⟩
  cases m with
  | zero =>
    exact ⟨.base0,True.intro,fun _ _ h h0 van =>
      chain (rev (sub_zero (zero w))) (rev (trace_recurrence h h0 van late))⟩
  | succ a =>
    have factor (b j : Nat) (hb : 0 < b) (hj : j < a+1) :
        ∃ E, inRange N E ∧ ∀ d p : Nat → Scalar w, newton d p → d 0 ≐ unit w →
          (∀ i, N < i → d i ≐ zero w) → evalExpr d p E ≐ d b *ᵣ p j := by
      rcases Nat.lt_or_ge N b with gt|le
      · exact ⟨.base0,True.intro,fun _ p _ _ van =>
          rev (chain (mc (van b gt) (refl (p j))) (mz _))⟩
      obtain ⟨E,r,ev⟩ := ih j hj
      exact ⟨.times (.coeff b) E,And.intro (And.intro hb le) r,fun d p h h0 van =>
        mc (refl (d b)) (ev d p h h0 van)⟩
    have rest (n : Nat) : ∀ σ : Nat → Nat, (∀ j, j ≤ n → σ j < a+1) →
        ∃ E, inRange N E ∧ ∀ d p : Nat → Scalar w, newton d p → d 0 ≐ unit w →
          (∀ i, N < i → d i ≐ zero w) →
          evalExpr d p E ≐ convolution (fun i => d (i+1)) (fun i => p (σ i)) n := by
      induction n with
      | zero =>
        intro σ b
        exact factor 1 (σ 0) (Nat.succ_pos 0) (b 0 (Nat.le_refl _))
      | succ n recu =>
        intro σ b
        obtain ⟨E,r,ev⟩ := factor (n+1+1) (σ 0) (Nat.succ_pos _) (b 0 (Nat.zero_le _))
        obtain ⟨F,s,fv⟩ := recu (fun i => σ (i+1)) (fun i hi => b (i+1) (Nat.succ_le_succ hi))
        exact ⟨.plus E F,And.intro r s,fun d p h h0 van => ac (ev d p h h0 van) (fv d p h h0 van)⟩
    obtain ⟨E,r,ev⟩ := rest a (fun i => i) (fun _ hi => Nat.succ_le_succ hi)
    exact ⟨.minus .base0 E,And.intro True.intro r,fun d p h h0 van =>
      chain (sc (refl (zero w)) (ev d p h h0 van)) (rev (trace_recurrence h h0 van late))⟩

#print axioms TraceExpr
#print axioms evalExpr
#print axioms inRange
#print axioms digitExpr
#print axioms convExpr
#print axioms newtonExpr
#print axioms digit_bound
#print axioms digit_eval
#print axioms conv_bound
#print axioms conv_eval
#print axioms polynomial_newton
#print axioms polynomial_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TraceClosure
