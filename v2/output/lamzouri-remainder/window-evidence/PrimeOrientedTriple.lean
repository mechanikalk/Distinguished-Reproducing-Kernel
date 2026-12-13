import PrimeHorizontalTrace

/-!
# Rotation of the three points on a horizontal chord

Record a choice of the second abscissa u above (x,y). The third is −x−u.
Rotating this list gives an order-three action. Its image on the product
of two copies of the elliptic curve is a genuine additive automorphism.
-/

namespace CompactDualSpectrum

section Product
variable {A : Type*} [AddCommGroup A]

/-- Rotate (P,Q,−P−Q), remembering just the first two entries. -/
def chordCycle : A × A ≃+ A × A where
  toFun a := (a.2, -a.1 - a.2)
  invFun a := (-a.1 - a.2, a.1)
  left_inv a := by ext <;> dsimp; abel
  right_inv a := by ext <;> dsimp; abel
  map_add' a b := by ext <;> dsimp; abel

theorem chordCycle_three (a : A × A) : chordCycle (chordCycle (chordCycle a)) = a := by
  change (-a.2 - (-a.1 - a.2), -(-a.1 - a.2) - (-a.2 - (-a.1 - a.2))) = a
  ext <;> dsimp <;> abel

theorem chordCycle_sum (a : A × A) : a + chordCycle a + chordCycle (chordCycle a) = 0 := by
  change a + (a.2, -a.1-a.2) + (-a.1-a.2, -a.2-(-a.1-a.2)) = 0
  ext <;> dsimp <;> abel

theorem chordCycle_nontrivial {a : A} (ha : a ≠ 0) :
    chordCycle (a, 0) ≠ (a, 0) := by
  intro h
  exact ha (congrArg Prod.fst h).symm

end Product

open WeierstrassCurve.Affine
variable {K : Type*} [Field K]

/-- Ordered roots of a horizontal section, with multiplicity. -/
@[ext] structure ChordLift (b : K) where
  x : K
  y : K
  u : K
  base : y^2 = cubicTrace x + b
  branch : u^2 + x*u + x^2 - 3 = 0

namespace ChordLift

variable {b : K}

def rotate (L : ChordLift b) : ChordLift b where
  x := L.u
  y := L.y
  u := -L.x-L.u
  base := by
    rw [L.base]
    unfold cubicTrace
    linear_combination (L.x-L.u) * L.branch
  branch := by linear_combination L.branch

def flip (L : ChordLift b) : ChordLift b where
  x := L.x
  y := L.y
  u := -L.x-L.u
  base := L.base
  branch := by linear_combination L.branch

theorem rotate_three (L : ChordLift b) : L.rotate.rotate.rotate = L := by
  ext <;> simp only [rotate] <;> ring

theorem flip_two (L : ChordLift b) : L.flip.flip = L := by
  ext <;> simp only [flip]; ring

theorem conjugate (L : ChordLift b) : L.flip.rotate.flip = L.rotate.rotate := by
  ext <;> simp only [rotate, flip]; ring

theorem orientation (L : ChordLift b) : (2*L.u+L.x)^2 = 3*(4-L.x^2) := by
  linear_combination 4 * L.branch

/-- The two possible orientations yield different projected abscissas
away from the ramification locus. -/
theorem no_descent (L : ChordLift b) (h : 3*(4-L.x^2) ≠ 0) :
    ¬ ∃ f : K → K → K, ∀ M : ChordLift b, f M.x M.y = M.rotate.x := by
  rintro ⟨f, hf⟩
  have he : L.u = -L.x-L.u := (hf L).symm.trans (hf L.flip)
  apply h
  have hz : 2*L.u+L.x = 0 := by linear_combination he
  rw [← L.orientation, hz, zero_pow (by decide : 2 ≠ 0)]

variable (hΔ : (minusThreeCurve b).Δ ≠ 0)
include hΔ in
theorem nonsingular (L : ChordLift b) :
    (minusThreeCurve b).Nonsingular L.x L.y := by
  rw [← equation_iff_nonsingular_of_Δ_ne_zero hΔ, equation_iff]
  simp only [minusThreeCurve, L.base, cubicTrace]
  ring

def point (L : ChordLift b) : (minusThreeCurve b).Point :=
  .some L.x L.y (L.nonsingular hΔ)

def pair (L : ChordLift b) : (minusThreeCurve b).Point × (minusThreeCurve b).Point :=
  (L.point hΔ, L.rotate.point hΔ)

variable [DecidableEq K]

theorem branches_add (L : ChordLift b) :
    L.rotate.point hΔ + L.rotate.rotate.point hΔ = -L.point hΔ := by
  obtain ⟨_, _, he⟩ := horizontal_trace hΔ (L.nonsingular hΔ) L.branch
    (show L.x + L.u + (-L.x-L.u) = 0 by ring)
  exact he

/-- The lifted cyclic permutation agrees with the product automorphism. -/
theorem equivariant (L : ChordLift b) :
    L.rotate.pair hΔ = chordCycle (L.pair hΔ) := by
  refine Prod.ext rfl ?_
  change L.rotate.rotate.point hΔ = -L.point hΔ - L.rotate.point hΔ
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (L.branches_add hΔ))

end ChordLift

namespace GridComparison.P256

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- An explicit orientation at the P-256 generator. -/
def generatorLift : ChordLift (bR : F) where
  x := xR
  y := yR
  u := 45811775858603596945907669106316114899136723698418587440561358611503954692807
  base := p256_generator_on_curve
  branch := by decide +kernel

theorem distinct_lifts :
    generatorLift.rotate.x ≠ generatorLift.x ∧
    generatorLift.rotate.rotate.x ≠ generatorLift.x ∧
    generatorLift.rotate.x ≠ generatorLift.rotate.rotate.x := by decide +kernel

theorem rotation_has_no_projection :
    ¬ ∃ f : F → F → F, ∀ M : ChordLift (bR : F), f M.x M.y = M.rotate.x :=
  generatorLift.no_descent (by decide +kernel)

theorem generator_cycle :
    ∃ hΔ : E.Δ ≠ 0, generatorLift.rotate.pair hΔ = chordCycle (generatorLift.pair hΔ) ∧
      generatorLift.rotate.point hΔ + generatorLift.rotate.rotate.point hΔ =
        -generatorLift.point hΔ := by
  have hΔ : E.Δ ≠ 0 := by rw [E, minusThree_discriminant]; decide +kernel
  exact ⟨hΔ, generatorLift.equivariant hΔ, generatorLift.branches_add hΔ⟩

end GridComparison.P256
end CompactDualSpectrum

#print axioms CompactDualSpectrum.chordCycle_three
#print axioms CompactDualSpectrum.chordCycle_sum
#print axioms CompactDualSpectrum.chordCycle_nontrivial
#print axioms CompactDualSpectrum.ChordLift.rotate_three
#print axioms CompactDualSpectrum.ChordLift.conjugate
#print axioms CompactDualSpectrum.ChordLift.equivariant
#print axioms CompactDualSpectrum.GridComparison.P256.rotation_has_no_projection
#print axioms CompactDualSpectrum.GridComparison.P256.generator_cycle
