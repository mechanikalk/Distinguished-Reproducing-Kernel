namespace Concise.Front
namespace Lifted
attribute [-instance] Rat.instDenselyNormedField Rat.instNormedField
attribute [local instance 3000] CommRing.toRing Rat.commRing

abbrev rep (a : Sequences) : Real := Real.ofCauchy (stored a)

theorem every (x : Real) : ∃ a : Sequences, x = rep a := by
  cases x with
  | ofCauchy q =>
    induction q using Quot.ind
    exact ⟨_,rfl⟩

theorem eq {a b : Sequences} (p : ∀ n : Nat, a n = b n) : rep a = rep b :=
  congrArg Real.ofCauchy (Quot.sound (eventual a b 0 (fun j _ => p j)))

theorem plus (a b : Sequences) : rep a + rep b = rep (a+b) :=
  (Real.ofCauchy_add _ _).symm

theorem neg (a : Sequences) : -rep a = rep (-a) :=
  (Real.ofCauchy_neg _).symm

theorem zero : (0:Real) = rep 0 := Real.ofCauchy_zero.symm

theorem right (x : Real) : x + 0 = x := by
  obtain ⟨a,rfl⟩ := every x
  rw [zero, plus]
  exact eq (fun n => add_zero (a n))

theorem left (x : Real) : 0 + x = x := by
  obtain ⟨a,rfl⟩ := every x
  rw [zero, plus]
  exact eq (fun n => zero_add (a n))

theorem cancel (x y : Real) : x - y + y = x := by
  obtain ⟨a,rfl⟩ := every x
  obtain ⟨b,rfl⟩ := every y
  change rep a + -rep b + rep b = _
  rw [neg, plus, plus]
  apply eq
  intro n
  change a n + -(b n) + b n = a n
  rw [add_assoc, neg_add_cancel, add_zero]

theorem components {a b : Complex} (r : a.re = b.re) (i : a.im = b.im) : a=b := by
  cases a
  cases b
  cases r
  cases i
  rfl

theorem atReal : oldType% Concise.AffineStabilizerMoment.sign_ofReal := by
  have h : -(0:Real) = 0 := by
    rw [zero,neg]
    exact eq (fun _ => neg_zero)
  intro x
  cases x
  · exact components rfl h.symm
  · rfl

theorem plusRight (z : Complex) : z+0=z := components (right _) (right _)
theorem plusLeft (z : Complex) : 0+z=z := components (left _) (left _)

theorem reduce (a b : Complex) : a-b+b=a := components (cancel _ _) (cancel _ _)

theorem recoverReductions : oldType% Concise.ProjectionCoefficientSemantics.scalar_reductions_of_formula :=
  fun a b _ => ⟨reduce _ _,(congrArg (fun t : Complex => t+b) (reduce (a-b) b)).trans (reduce _ _)⟩

theorem standard : oldType% Concise.FrameCompletionExtension.auxiliaryFrame_standard := by
  intro p q
  apply funext
  intro x
  cases x
  · rfl
  · rfl
  · rfl
  · apply funext
    intro i
    cases i with
    | mk n lt =>
      cases n with
      | zero => exact (plusRight ((1:Complex)+0)).trans (plusRight _)
      | succ n =>
        cases n with
        | zero => exact (plusRight ((0:Complex)+1)).trans (plusLeft _)
        | succ n =>
          cases n with
          | zero => exact (congrArg (fun z : Complex => z+1) (plusRight 0)).trans (plusLeft _)
          | succ n => exact (Nat.not_succ_le_self 3 (Nat.le_trans
              (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
                (Nat.succ_le_succ (Nat.zero_le _))))) lt)).elim
  · rfl
  · rfl

end Lifted
end Concise.Front
