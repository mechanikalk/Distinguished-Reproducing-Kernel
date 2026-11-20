import Drk.Papers.NoFreeParameters.CommutatorSelection
import Drk.Papers.NoFreeParameters.KernelJetCarrier

/-!
The native product pair construction applies the existing tangent double
commutator separately in each factor. It is not the joined CHn pair generator
on the sum of the two coordinate carriers.

If the entering displacement is (u,0), the second factor's pair block and its
trace correction both vanish for EVERY second displacement. Hence the native
product action annihilates every vector (0,y). A nonzero scalar quadratic on
the full product carrier is impossible whenever the second factor is nonzero.
No stabilizer covariance, trace balance, noncollinearity, or kernel formula is
used in this obstruction. A common sign change, including the compact versus
noncompact bracket convention, cannot remove this null direction.
The direct kernel-failure endpoint tests the event R=epsilon*Q itself.
An exponential or Cayley transform can instead fix the inactive factor;
those transforms are only excluded here if the construction independently
requires their generator to have a nonzero scalar square on the full carrier.

For CP1 times CP1 (and the noncompact dual) the explicitly calculated factor
action is 2(u_j star(v_j)-v_j star(u_j)) x_j. The theorem tests the specified
native pair construction at an axis anchor; it does not assert that an
unspecified admitted domain must contain that input, or identify every
possible product reproductive rule with this pair construction.
-/

noncomputable section
namespace Drk.FPL.ProductPairReturn

open Matrix CommutatorSelection

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

-- Review role: SUPPORT | ProductPairReturn.Carrier
abbrev Carrier (ι κ : Type*) := (ι → ℂ) × (κ → ℂ)

/-- Keep the two native pair brackets separate in the product Lie algebra. -/
-- Review role: SUPPORT | ProductPairReturn.productAction
def productAction (u v x : Carrier ι κ) : Carrier ι κ :=
  ((tangentGenerator u.1 v.1).mulVec x.1,
   (tangentGenerator u.2 v.2).mulVec x.2)

/-- A common normalization or compact-dual sign still has the same nullspace. -/
-- Review role: SUPPORT | ProductPairReturn.signedProductAction
def signedProductAction (ε : ℂ) (u v x : Carrier ι κ) : Carrier ι κ :=
  ε • productAction u v x

-- Review role: BRIDGE | ProductPairReturn.tangentGenerator_zero_left
theorem tangentGenerator_zero_left (v : ι → ℂ) : tangentGenerator 0 v = 0 := by
  have hp : CommutatorSelection.pairBlock (0 : ι → ℂ) v = 0 := by
    ext i j
    simp [CommutatorSelection.pairBlock]
  simp [tangentGenerator, hp]

/-- Each factor is exactly the already calculated displacement double bracket. -/
-- Review role: BRIDGE | ProductPairReturn.productAction_double_commutator
theorem productAction_double_commutator (u v x : Carrier ι κ) :
    productAction u v x =
      ((fun i => ⁅⁅displacement u.1, displacement v.1⁆, displacement x.1⁆ (some i) none),
       (fun i => ⁅⁅displacement u.2, displacement v.2⁆, displacement x.2⁆ (some i) none)) := by
  apply Prod.ext <;> funext i <;>
    exact (double_commutator_tangent _ _ _ i).symm

/-- An arbitrary second displacement cannot activate a factor absent from
the first displacement: its native bracket is identically zero. -/
-- Review role: MAIN | ProductPairReturn.productAction_axis_kills_second
theorem productAction_axis_kills_second (u : ι → ℂ) (v : Carrier ι κ) (y : κ → ℂ) :
    productAction (u, 0) v (0, y) = 0 := by
  simp [productAction, tangentGenerator_zero_left]

-- Review role: BRIDGE | ProductPairReturn.signedProductAction_axis_kills_second
theorem signedProductAction_axis_kills_second (ε : ℂ) (u : ι → ℂ)
    (v : Carrier ι κ) (y : κ → ℂ) :
    signedProductAction ε (u, 0) v (0, y) = 0 := by
  simp [signedProductAction, productAction_axis_kills_second]

/-- The whole-carrier nonzero scalar-square condition fails on a concrete
nonzero direction in the other factor, without trace or symmetry premises. -/
-- Review role: MAIN | ProductPairReturn.no_product_nonzero_quadratic
theorem no_product_nonzero_quadratic (ε : ℂ) (u : ι → ℂ)
    (v : Carrier ι κ) (y : κ → ℂ) (hy : y ≠ 0) (c : ℂ) (hc : c ≠ 0) :
    ¬ ∀ x, signedProductAction ε (u, 0) v (signedProductAction ε (u, 0) v x) = c • x := by
  intro hquad
  have h := hquad (0, y)
  rw [signedProductAction_axis_kills_second] at h
  have hs : (0 : κ → ℂ) = c • y := by
    simpa [signedProductAction, productAction] using congrArg Prod.snd h
  exact hy ((smul_eq_zero.mp hs.symm).resolve_left hc)

/-- Any nonempty second coordinate factor supplies the required nonzero
direction; it is not a new geometric rank or response assumption. -/
-- Review role: MAIN | ProductPairReturn.no_product_nonzero_quadratic_nonempty
theorem no_product_nonzero_quadratic_nonempty [Nonempty κ] (ε : ℂ) (u : ι → ℂ)
    (v : Carrier ι κ) (c : ℂ) (hc : c ≠ 0) :
    ¬ ∀ x, signedProductAction ε (u, 0) v (signedProductAction ε (u, 0) v x) = c • x := by
  apply no_product_nonzero_quadratic ε u v (fun _ => 1) _ c hc
  intro hzero
  have h := congrFun hzero (Classical.choice inferInstance)
  norm_num at h

/-- The single-factor CP1/CH1 native tangent bracket retains its trace term,
giving the factor TWO rather than the joined two-coordinate pair formula. -/
-- Review role: MAIN | ProductPairReturn.oneDimensional_formula
theorem oneDimensional_formula (a b x : ℂ) (j : Fin 1) :
    (tangentGenerator (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)).mulVec
      (fun _ : Fin 1 => x) j = 2 * (a * star b - b * star a) * x := by
  fin_cases j
  simp [tangentGenerator, CommutatorSelection.pairBlock, Matrix.mulVec, dotProduct,
    Matrix.trace]
  ring_nf
  simp

/-- On the product of two complex lines the native action is diagonal, with
each entry supplied by its OWN one-dimensional displacement pair. -/
-- Review role: MAIN | ProductPairReturn.cp1_product_formula
theorem cp1_product_formula (u v x : ℂ × ℂ) :
    productAction
      ((fun _ : Fin 1 => u.1), (fun _ : Fin 1 => u.2))
      ((fun _ : Fin 1 => v.1), (fun _ : Fin 1 => v.2))
      ((fun _ : Fin 1 => x.1), (fun _ : Fin 1 => x.2)) =
      ((fun _ : Fin 1 => 2 * (u.1 * star v.1 - v.1 * star u.1) * x.1),
       (fun _ : Fin 1 => 2 * (u.2 * star v.2 - v.2 * star u.2) * x.2)) := by
  apply Prod.ext <;> funext j <;> exact oneDimensional_formula _ _ _ j

/-- The product uses the canonical degree-two kernel of each complex line,
with the same sign in both factors. -/
-- Review role: SUPPORT | ProductPairReturn.cp1Kernel
def cp1Kernel (compact : Bool) (z w : Carrier (Fin 1) (Fin 1)) : ℂ :=
  KernelJetCarrier.kernel compact 2 z.1 w.1 * KernelJetCarrier.kernel compact 2 z.2 w.2

-- Review role: SUPPORT | ProductPairReturn.secondProbe
def secondProbe : Carrier (Fin 1) (Fin 1) := (0, fun _ => (1 / 2 : ℂ))

-- Review role: SUPPORT | ProductPairReturn.InBidisc
def InBidisc (z : Carrier (Fin 1) (Fin 1)) : Prop :=
  (∀ i, ‖z.1 i‖ < 1) ∧ ∀ i, ‖z.2 i‖ < 1

-- Review role: BRIDGE | ProductPairReturn.secondProbe_interior
theorem secondProbe_interior : InBidisc secondProbe := by
  constructor <;> intro i <;> norm_num [secondProbe, norm_div]

/-- The probe is visible to both native kernels despite the generator's zero
response. No normalization of either kernel is changed. -/
-- Review role: MAIN | ProductPairReturn.secondProbe_kernel_values
theorem secondProbe_kernel_values :
    cp1Kernel true secondProbe secondProbe = (25 / 16 : ℂ) ∧
      cp1Kernel false secondProbe secondProbe = (16 / 9 : ℂ) := by
  constructor <;> norm_num [cp1Kernel, secondProbe, KernelJetCarrier.kernel,
    KernelJetCarrier.overlap, map_ofNat]

/-- Exact return of R=epsilon*Q already fails on an interior probe, without
requiring a separately supplied quadratic, covariance or trace identity. -/
-- Review role: MAIN | ProductPairReturn.no_cp1_kernel_return_on_bidisc
theorem no_cp1_kernel_return_on_bidisc (compact : Bool) (ε : ℂ)
    (u : Fin 1 → ℂ) (v : Carrier (Fin 1) (Fin 1)) :
    ¬ ∀ z w, InBidisc z → InBidisc w →
      cp1Kernel compact (signedProductAction ε (u, 0) v z)
        (signedProductAction ε (u, 0) v w) = cp1Kernel compact z w := by
  intro hreturn
  have h := hreturn secondProbe secondProbe secondProbe_interior secondProbe_interior
  have hz : signedProductAction ε (u, 0) v secondProbe = 0 :=
    signedProductAction_axis_kills_second ε u v _
  rw [hz] at h
  cases compact
  · rw [secondProbe_kernel_values.2] at h
    norm_num [cp1Kernel, KernelJetCarrier.kernel, KernelJetCarrier.overlap] at h
  · rw [secondProbe_kernel_values.1] at h
    norm_num [cp1Kernel, KernelJetCarrier.kernel, KernelJetCarrier.overlap] at h

end Drk.FPL.ProductPairReturn


open Drk.FPL.ProductPairReturn

example (v : Carrier (Fin 1) (Fin 1)) (c : ℂ) (hc : c ≠ 0) :
    ¬ ∀ x, signedProductAction 1 ((fun _ => 1), 0) v
      (signedProductAction 1 ((fun _ => 1), 0) v x) = c • x :=
  no_product_nonzero_quadratic_nonempty 1 (fun _ => 1) v c hc

example (v : Carrier (Fin 1) (Fin 1)) (c : ℂ) (hc : c ≠ 0) :
    ¬ ∀ x, signedProductAction (-1) ((fun _ => 1), 0) v
      (signedProductAction (-1) ((fun _ => 1), 0) v x) = c • x :=
  no_product_nonzero_quadratic_nonempty (-1) (fun _ => 1) v c hc

#print axioms tangentGenerator_zero_left
#print axioms productAction_double_commutator
#print axioms productAction_axis_kills_second
#print axioms signedProductAction_axis_kills_second
#print axioms no_product_nonzero_quadratic
#print axioms no_product_nonzero_quadratic_nonempty
#print axioms oneDimensional_formula
#print axioms cp1_product_formula
#print axioms secondProbe_interior
#print axioms secondProbe_kernel_values
#print axioms no_cp1_kernel_return_on_bidisc