import PrimeHesseLoops

/-!
# Changing fibers and lifting an entire compatible sequence

A compatible sequence with the ordinary transition maps stays above a
single base point. Explicit inter-fiber identifications give an equivalence
of inverse limits for the transported transitions. A second construction
uses the Chinese remainder theorem separately at every level to leave
the entire 3-primary limit unchanged while prescribing the rational action.
-/

namespace CompactDualSpectrum.GridComparison.P256.Hesse.Tower

universe u v
variable {X : ℕ → Type u} {Y : ℕ → Type v}

/-- Sections of a tower of sets. For the Tate module these are the
sequences of torsion points compatible under tripling. -/
def Sections (q : ∀ r, X (r+1) → X r) :=
  {x : ∀ r, X r // ∀ r, q r (x (r+1)) = x r}

/-- When the transition maps preserve the parameter, coherence fixes
the parameter at every level. -/
theorem base_constant {B : Type*} (q : ∀ r, X (r+1) → X r)
    (tag : ∀ r, X r → B) (h : ∀ r x, tag r (q r x) = tag (r+1) x)
    (x : Sections q) (r : ℕ) : tag r (x.val r) = tag 0 (x.val 0) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [← h, x.property r, ih]

/-- If C r transports from the fixed fiber to the fiber at level r,
the new transition is C r ∘ q r ∘ (C (r+1))⁻¹. -/
def transport (q : ∀ r, X (r+1) → X r) (C : ∀ r, X r ≃ Y r) (r : ℕ) :
    Y (r+1) → Y r := fun y => C r (q r ((C (r+1)).symm y))

def transportEquiv (q : ∀ r, X (r+1) → X r) (C : ∀ r, X r ≃ Y r) :
    Sections q ≃ Sections (transport q C) where
  toFun x := ⟨fun r => C r (x.val r), fun r => by simp [transport, x.property r]⟩
  invFun y := ⟨fun r => (C r).symm (y.val r), fun r => by
    apply (C r).injective
    rw [Equiv.apply_symm_apply]
    exact y.property r⟩
  left_inv x := by
    apply Subtype.ext
    funext r
    exact Equiv.symm_apply_apply _ _
  right_inv y := by
    apply Subtype.ext
    funext r
    exact Equiv.apply_symm_apply _ _

theorem transported_section (q : ∀ r, X (r+1) → X r) (C : ∀ r, X r ≃ Y r)
    (x : Sections q) (r : ℕ) :
    (transportEquiv q C x).val r = C r (x.val r) := rfl

variable {A : Type*} [AddCommGroup A]

/-- A sequence of approximating maps that gives compatible restrictions. -/
def Coherent (f : ℕ → A →+ A) : Prop :=
  ∀ k r : ℕ, k ≤ r → ∀ x : A, (3^k : ℕ) • x = 0 → f r x = f k x

/-- For *any* choice of g the approximants can be modified by integer
linear combinations. All restrictions at current and lower levels are
retained while every restriction on nR-torsion agrees with g. -/
theorem prescribe_all (f : ℕ → A →+ A) (hf : Coherent f) (g : A →+ A) :
    ∃ a b : ℕ → ℤ, ∃ F : ℕ → A →+ A,
      (∀ r, F r = a r • f r + b r • g) ∧ Coherent F ∧
      (∀ k r : ℕ, k ≤ r → ∀ x : A, (3^k : ℕ) • x = 0 → F r x = f k x) ∧
      (∀ r, ∀ x : A, nR • x = 0 → F r x = g x) := by
  choose a b ha hb using fun r => restrictions_independent (f r) g r
  let F : ℕ → A →+ A := fun r => a r • f r + b r • g
  have hp (k r : ℕ) (hle : k ≤ r) (x : A) (hx : (3^k : ℕ) • x = 0) :
      F r x = f k x := by
    have hx' : (3^r : ℕ) • x = 0 := by
      obtain ⟨m, hm⟩ := pow_dvd_pow (3 : ℕ) hle
      rw [hm, mul_comm, mul_smul, hx, smul_zero]
    exact (ha r x hx').trans (hf k r hle x hx)
  exact ⟨a, b, F, fun _ => rfl,
    fun k r h x hx => (hp k r h x hx).trans (hp k k le_rfl x hx).symm, hp, hb⟩

end CompactDualSpectrum.GridComparison.P256.Hesse.Tower

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.base_constant
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.transportEquiv
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.transported_section
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.prescribe_all

