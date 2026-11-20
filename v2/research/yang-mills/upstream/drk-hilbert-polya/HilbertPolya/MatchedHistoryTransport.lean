import HilbertPolya.FourSlotHistory

/-!
Transport of a given operator through all four actual return frames. The
history lift intertwines the same operator at every event and commutes with
simultaneous history advance. On consistent histories its eigenmatching is
exactly that of the original operator. The construction does not select an
operator, its spectrum, or an arithmetic matching condition.
-/
noncomputable section
namespace HilbertPolya.MatchedHistoryTransport

open HilbertPolya.FourSlotHistory

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The same operator, represented in the four successive return frames.
The inverse powers are written explicitly using an order-four return. -/
def lift (R A : E →ₗ[ℂ] E) : History E →ₗ[ℂ] History E where
  toFun x := ![A (x 0), R (A (R (R (R (x 1))))),
    R (R (A (R (R (x 2))))), R (R (R (A (R (x 3)))))]
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

theorem lift_history (R A : E →ₗ[ℂ] E)
    (hR : ∀ f, R (R (R (R f))) = f) (f : E) :
    lift R A (history R f) = history R (A f) := by
  ext i
  fin_cases i <;> simp [lift, history, hR]

theorem advance_lift (R A : E →ₗ[ℂ] E)
    (hR : ∀ f, R (R (R (R f))) = f) (x : History E) :
    advance R (lift R A x) = lift R A (advance R x) := by
  ext i
  fin_cases i <;> simp [advance, lift, hR]

theorem lift_preserves_matching (R A : E →ₗ[ℂ] E)
    (hR : ∀ f, R (R (R (R f))) = f) (x : History E)
    (hx : advance R x = x) : advance R (lift R A x) = lift R A x := by
  rw [advance_lift R A hR, hx]

theorem lift_comp (R A B : E →ₗ[ℂ] E)
    (hR : ∀ f, R (R (R (R f))) = f) :
    lift R (A.comp B) = (lift R A).comp (lift R B) := by
  apply LinearMap.ext
  intro x
  funext i
  fin_cases i <;> simp [lift, hR]

theorem lift_id (R : E →ₗ[ℂ] E)
    (hR : ∀ f, R (R (R (R f))) = f) :
    lift R LinearMap.id = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext i
  fin_cases i <;> simp [lift, hR]

theorem lift_injective (R : E →ₗ[ℂ] E) : Function.Injective (lift R) := by
  intro A B h
  ext f
  have hx := congrArg (fun L : History E →ₗ[ℂ] History E => L (history R f) 0) h
  exact hx

theorem history_smul (R : E →ₗ[ℂ] E) (z : ℂ) (f : E) :
    history R (z • f) = z • history R f := by
  ext i
  fin_cases i <;> simp [history]

/-- Reproductive history adds no eigenvalue restriction to the given
operator: the same equation is transported through the other three slots. -/
theorem history_eigenmatching_iff (R A : E →ₗ[ℂ] E)
    (hR : ∀ f, R (R (R (R f))) = f) (z : ℂ) (f : E) :
    lift R A (history R f) = z • history R f ↔ A f = z • f := by
  rw [lift_history R A hR, ← history_smul]
  exact (history_injective R).eq_iff

theorem matched_eigenmatching_iff (R A : E →ₗ[ℂ] E)
    (hR : ∀ f, R (R (R (R f))) = f) (z : ℂ) (x : History E)
    (hx : advance R x = x) :
    lift R A x = z • x ↔ A (x 0) = z • x 0 := by
  obtain ⟨f, _, rfl⟩ := (fixed_history_iff R x).1 hx
  exact history_eigenmatching_iff R A hR z f

theorem history_ne_zero_iff (R : E →ₗ[ℂ] E) (f : E) :
    history R f ≠ 0 ↔ f ≠ 0 := by
  constructor
  · intro h hf
    apply h
    simp [hf, history]
  · intro hf h
    exact hf (congrFun h 0)

/-- Nonzero eigenmatching in the reproduced history is equivalent to
nonzero eigenmatching of the same supplied operator on the first slot. -/
theorem exists_matched_eigen_iff (R A : E →ₗ[ℂ] E)
    (hR : ∀ f, R (R (R (R f))) = f) (z : ℂ) :
    (∃ x : History E, x ≠ 0 ∧ advance R x = x ∧ lift R A x = z • x) ↔
      ∃ f : E, f ≠ 0 ∧ A f = z • f := by
  constructor
  · rintro ⟨x, hx, hfixed, hA⟩
    obtain ⟨f, _, rfl⟩ := (fixed_history_iff R x).1 hfixed
    exact ⟨f, (history_ne_zero_iff R f).1 hx,
      (history_eigenmatching_iff R A hR z f).1 hA⟩
  · rintro ⟨f, hf, hA⟩
    exact ⟨history R f, (history_ne_zero_iff R f).2 hf,
      (history_fixed_iff R f).2 (hR f),
      (history_eigenmatching_iff R A hR z f).2 hA⟩

open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
  HilbertPolya.NativeReturnResolvent

/-- Instantiation on the actual section carrier, for either compact sign. -/
theorem actual_lift_history {compact : Bool} {Index : Type*}
    (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (A : sectionSpan compact →ₗ[ℂ] sectionSpan compact) (f : sectionSpan compact) :
    lift (returnOperator s) A (history (returnOperator s) f) =
      history (returnOperator s) (A f) :=
  lift_history _ A (returnOperator_fourth s hs) f

/-- A consistently transported operator retains exactly its original
eigenmatching on the actual reproductive histories. -/
theorem actual_history_eigenmatching_iff {compact : Bool} {Index : Type*}
    (s : State compact Index) (hs : GluedAdmitted compact Index s)
    (A : sectionSpan compact →ₗ[ℂ] sectionSpan compact)
    (z : ℂ) (f : sectionSpan compact) :
    lift (returnOperator s) A (history (returnOperator s) f) =
        z • history (returnOperator s) f ↔ A f = z • f :=
  history_eigenmatching_iff _ A (returnOperator_fourth s hs) z f

end HilbertPolya.MatchedHistoryTransport
