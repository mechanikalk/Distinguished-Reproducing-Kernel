import PrimeK3Quotient

/-!
# The difference of the two rotations and its return on two curves

This is a quotient of group-valued points by the three rotations. For
geometric points it models the orbit relation of the singular quotient.
It does not identify the resolution with that quotient, or every rational
point of the quotient with a rational lift.
-/

namespace CompactDualSpectrum.GridComparison.P256.K3

variable {A : Type*} [AddCommGroup A]

def Same (x y : A × A) : Prop :=
  y = x ∨ y = chordCycle x ∨ y = chordCycle (chordCycle x)

def cycleSetoid (A : Type*) [AddCommGroup A] : Setoid (A × A) where
  r := Same
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      rintro x y (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (chordCycle_three _).symm)
      · exact Or.inr (Or.inl (chordCycle_three _).symm)
    trans := by
      rintro x y z (rfl | rfl | rfl) (rfl | rfl | rfl) <;>
        simp [Same, chordCycle_three] }

abbrev OrbitSpace (A : Type*) [AddCommGroup A] := Quotient (cycleSetoid A)

def q (x : A × A) : OrbitSpace A := Quotient.mk _ x

theorem q_eq {x y : A × A} : q x = q y ↔ Same x y := by
  constructor
  · exact Quotient.exact
  · intro h
    apply Quotient.sound
    exact h

@[simp] theorem q_cycle (x : A × A) : q (chordCycle x) = q x :=
  (q_eq.mpr (Or.inr (Or.inl rfl))).symm

def descend (f : A × A → A × A)
    (h : ∀ z, q (f (chordCycle z)) = q (f z)) : OrbitSpace A → OrbitSpace A :=
  Quotient.lift (fun z => q (f z)) (by
    intro x y hxy
    change Same x y at hxy
    rcases hxy with rfl | rfl | rfl
    · rfl
    · exact (h _).symm
    · exact ((h _).trans (h _)).symm)

/-- The two maps come from triples (P,0,−P) and (P,P,−2P). -/
def axis (x : A) : OrbitSpace A := q (x,0)
def diagonal (x : A) : OrbitSpace A := q (x,x)

theorem axis_injective : Function.Injective (axis (A := A)) := by
  intro x y h
  rcases q_eq.mp h with e | e | e
  · exact (congrArg Prod.fst e).symm
  · change (y, (0:A)) = (0,-x-0) at e
    simp only [Prod.mk.injEq, sub_zero] at e
    exact (neg_eq_zero.mp e.2.symm).trans e.1.symm
  · change (y, (0:A)) = (-x-0, -(0:A)-(-x-0)) at e
    simp only [Prod.mk.injEq, sub_zero, neg_zero, zero_sub, neg_neg] at e
    rw [← e.2, e.1, ← e.2, neg_zero]

theorem diagonal_injective : Function.Injective (diagonal (A := A)) := by
  intro x y h
  rcases q_eq.mp h with e | e | e
  · exact (congrArg Prod.fst e).symm
  · exact (congrArg Prod.fst e).symm
  · have t := congrArg Prod.snd e
    change y = -x - (-x - x) at t
    rw [t]
    abel

/-- On the product J = R − R² = R(1 − R). -/
def skew (z : A × A) : A × A := chordCycle z - chordCycle (chordCycle z)

theorem skew_commutes (z : A × A) : skew (chordCycle z) = chordCycle (skew z) := by
  simp only [skew, map_sub]

theorem skew_as_difference (z : A × A) :
    q (skew z) = q (z - chordCycle z) := by
  rw [← q_cycle (z - chordCycle z), map_sub]
  rfl

theorem skew_square (z : A × A) : skew (skew z) = (-3 : ℤ) • z := by
  simp only [skew, map_sub, chordCycle_three]
  have h := chordCycle_sum z
  rw [show chordCycle (chordCycle z) = -(z + chordCycle z) from
    eq_neg_of_add_eq_zero_right h]
  abel

theorem skew_kernel (z : A × A) : skew z = 0 ↔ z.2 = z.1 ∧ (3 : ℕ) • z.1 = 0 := by
  rw [skew, sub_eq_zero, chordCycle.injective.eq_iff, eq_comm, ← k3_fixed_iff]

def step : OrbitSpace A → OrbitSpace A :=
  descend skew (fun z => by rw [skew_commutes, q_cycle])

theorem step_q (z : A × A) : step (q z) = q (skew z) := rfl

theorem step_twice (z : A × A) : step (step (q z)) = q ((-3 : ℤ) • z) := by
  rw [step_q, step_q, skew_square]

theorem step_axis (x : A) : step (axis x) = diagonal x := by
  rw [axis, step_q, skew_as_difference, diagonal]
  have e : (x, (0:A)) - chordCycle (x,0) = (x,x) := by
    change (x, (0:A)) - (0,-x-0) = (x,x)
    ext <;> simp
  rw [e]

theorem step_diagonal (x : A) : step (diagonal x) = axis ((-3 : ℤ) • x) := by
  rw [← step_axis, axis, step_twice, axis]
  simp

theorem axis_return (x y : A) :
    step (step (axis x)) = axis y ↔ y = (-3 : ℤ) • x := by
  rw [step_axis, step_diagonal, axis_injective.eq_iff, eq_comm]

/-- Swapping the two entries reverses the cyclic orientation. -/
theorem swap_cycle (z : A × A) :
    Prod.swap (chordCycle z) = chordCycle (chordCycle (Prod.swap z)) := by
  rcases z with ⟨x,y⟩
  change (-x-y,y) = (-y-x,-x-(-y-x))
  ext <;> dsimp <;> abel

def reverse : OrbitSpace A → OrbitSpace A :=
  descend Prod.swap (fun z => by rw [swap_cycle, q_cycle, q_cycle])

theorem reverse_axis (x : A) : reverse (axis x) = axis (-x) := by
  change q (0,x) = q (-x,0)
  rw [← q_cycle (-x,0)]
  change q (0,x) = q (0,- -x-0)
  simp

theorem reverse_diagonal (x : A) : reverse (diagonal x) = diagonal x := rfl

theorem reverse_step_return (x : A) :
    reverse (step (step (axis x))) = axis ((3 : ℤ) • x) := by
  rw [step_axis, step_diagonal, reverse_axis, neg_smul, neg_neg]

end CompactDualSpectrum.GridComparison.P256.K3

#print axioms CompactDualSpectrum.GridComparison.P256.K3.q_eq
#print axioms CompactDualSpectrum.GridComparison.P256.K3.axis_injective
#print axioms CompactDualSpectrum.GridComparison.P256.K3.diagonal_injective
#print axioms CompactDualSpectrum.GridComparison.P256.K3.skew_square
#print axioms CompactDualSpectrum.GridComparison.P256.K3.skew_kernel
#print axioms CompactDualSpectrum.GridComparison.P256.K3.step_twice
#print axioms CompactDualSpectrum.GridComparison.P256.K3.step_axis
#print axioms CompactDualSpectrum.GridComparison.P256.K3.step_diagonal
#print axioms CompactDualSpectrum.GridComparison.P256.K3.axis_return
#print axioms CompactDualSpectrum.GridComparison.P256.K3.reverse_step_return
