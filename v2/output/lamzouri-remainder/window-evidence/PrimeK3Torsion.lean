import PrimeK3Return
import PrimeJacobianGluing

/-!
# The same rotation on the Jacobian and on the surface cover

All inputs concerning maps on the Jacobian are fields of JacobianPairing
and Companion. The kernel of the difference on the ordered pair is the
same abstract group as the kernel gluing the three elliptic factors.
-/

namespace CompactDualSpectrum.GridComparison.P256.K3

open JacobianPairing

variable {A J B : Type*} [AddCommGroup A] [AddCommGroup J] [AddCommGroup B]

def skewHom : A × A →+ A × A where
  toFun := skew
  map_zero' := by simp [skew]
  map_add' x y := by simp only [skew, map_add]; abel

def diagonalEquiv : threePart A ≃+ (skewHom (A := A)).ker where
  toFun t := ⟨(t,t), (skew_kernel _).mpr ⟨rfl,t.property⟩⟩
  invFun z := ⟨z.val.1, ((skew_kernel _).mp z.property).2⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext rfl ((skew_kernel _).mp z.property).1.symm)
  map_add' _ _ := rfl

variable {H : JacobianPairing J A} (C : H.Companion B)

/-- The geometric 3-torsion appears diagonally on the K3 cover and
anti-diagonally with its partner in the kernel of the addition isogeny. -/
noncomputable def gluingEquiv : C.sumMap.ker ≃+ (skewHom (A := A)).ker :=
  C.kernelEquiv.trans diagonalEquiv

theorem gluingEquiv_apply (z : C.sumMap.ker) :
    (gluingEquiv C z).val = (z.val.1,z.val.1) := rfl

def pair (H : JacobianPairing J A) : J →+ A × A := H.q₀.prod H.q₁

def difference (H : JacobianPairing J A) : J →+ J := H.R - H.R.comp H.R

theorem pair_difference (H : JacobianPairing J A) (z : J) :
    pair H (difference H z) = skew (pair H z) := by
  have h (u : J) : pair H (H.R u) = chordCycle (pair H u) := H.rotated_pair _
  change pair H (H.R z - H.R (H.R z)) = _
  rw [map_sub, h, h, h]
  rfl

theorem step_from_jacobian (H : JacobianPairing J A) (z : J) :
    q (pair H (difference H z)) = step (q (pair H z)) := by
  rw [pair_difference, step_q]

theorem companion_kernel (z : J) :
    z ∈ C.j.range ↔ pair H z = 0 := by
  rw [C.range_iff]
  exact Prod.mk.injEq .. |>.symm.to_iff

theorem jacobian_return (z : J) :
    difference H (difference H z) - (-3 : ℤ) • z ∈ C.j.range := by
  rw [companion_kernel, map_sub, pair_difference, pair_difference, skew_square,
    map_zsmul, sub_self]

/-- Under the fixed part and cardinality inputs the gluing also provides
an additive bijection of the two geometric 3-torsion groups. -/
theorem glue_bijective [Finite (threePart A)] [Finite (threePart B)]
    (hr : ∀ x : A, H.R (H.i₁ x) = H.i₀ x)
    (hfix : ∀ z : J, H.R z = z → z ∈ C.j.range)
    (hcard : Nat.card (threePart A) = Nat.card (threePart B)) :
    Function.Bijective C.glue := by
  exact (Nat.bijective_iff_injective_and_card C.glue).mpr
    ⟨C.glue_injective hr hfix,hcard⟩

end CompactDualSpectrum.GridComparison.P256.K3

#print axioms CompactDualSpectrum.GridComparison.P256.K3.gluingEquiv_apply
#print axioms CompactDualSpectrum.GridComparison.P256.K3.pair_difference
#print axioms CompactDualSpectrum.GridComparison.P256.K3.step_from_jacobian
#print axioms CompactDualSpectrum.GridComparison.P256.K3.jacobian_return
#print axioms CompactDualSpectrum.GridComparison.P256.K3.glue_bijective
