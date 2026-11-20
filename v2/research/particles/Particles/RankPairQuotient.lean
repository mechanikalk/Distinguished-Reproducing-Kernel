import Particles.DeterminantComparison
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! The quotient theorem for the automorphisms of the determinant comparison.
The covering group and its central kernel are calculated explicitly. -/
noncomputable section
set_option autoImplicit false
namespace Particles.RankPairQuotient
open Particles.UnitaryTools Particles.DeterminantComparison

abbrev Cover := SU CarrierIndex × SU FrameIndex × Circle

def cover : Cover →* DeterminantComparison.Group where
  toFun x := ⟨(scalar CarrierIndex (x.2.2 ^ 2) * x.1.val,
      scalar FrameIndex (x.2.2 ^ 3) * x.2.1.val), by
    apply (mem_group _).mpr
    simp only [map_mul, det_scalar,
      (show det CarrierIndex x.1.val = 1 from x.1.property),
      (show det FrameIndex x.2.1.val = 1 from x.2.1.property), mul_one,
      Fintype.card_sum, Fintype.card_fin, ← pow_mul]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;>
      simp [scalar, mul_pow, smul_smul, mul_comm]

@[simp] theorem cover_fst (x : Cover) : (cover x).val.1 =
    scalar CarrierIndex (x.2.2 ^ 2) * x.1.val := rfl

@[simp] theorem cover_snd (x : Cover) : (cover x).val.2 =
    scalar FrameIndex (x.2.2 ^ 3) * x.2.1.val := rfl

theorem cover_surjective : Function.Surjective cover := by
  intro p
  let z := sixthRoot (det CarrierIndex p.val.1)
  have hz : z ^ 6 = det CarrierIndex p.val.1 := sixthRoot_pow _
  have hp := (mem_group p.val).mp p.property
  let A : SU CarrierIndex := ⟨scalar CarrierIndex (z ^ 2)⁻¹ * p.val.1, by
    change det CarrierIndex _ = 1
    simp only [map_mul, det_scalar, Fintype.card_sum, Fintype.card_fin, inv_pow,
      ← pow_mul]
    norm_num only at *
    rw [hz, inv_mul_cancel]⟩
  let B : SU FrameIndex := ⟨scalar FrameIndex (z ^ 3)⁻¹ * p.val.2, by
    change det FrameIndex _ = 1
    simp only [map_mul, det_scalar, Fintype.card_fin, inv_pow, ← pow_mul]
    norm_num only at *
    rw [hz, hp, inv_mul_cancel]⟩
  refine ⟨(A, B, z), ?_⟩
  apply Subtype.ext
  apply Prod.ext <;> simp [A, B, cover, ← mul_assoc]

/-- Exact kernel, including both special-unitary factors and the sixth-root condition. -/
theorem mem_cover_kernel (x : Cover) : x ∈ cover.ker ↔
    x.2.2 ^ 6 = 1 ∧
    x.1.val = scalar CarrierIndex (x.2.2 ^ 2)⁻¹ ∧
    x.2.1.val = scalar FrameIndex (x.2.2 ^ 3)⁻¹ := by
  constructor
  · intro h
    have hpair : (cover x).val = 1 := congrArg Subtype.val h
    have hA : scalar CarrierIndex (x.2.2 ^ 2) * x.1.val = 1 := congrArg Prod.fst hpair
    have hB : scalar FrameIndex (x.2.2 ^ 3) * x.2.1.val = 1 := congrArg Prod.snd hpair
    have hd := congrArg (det CarrierIndex) hA
    have hz : x.2.2 ^ 6 = 1 := by
      simpa [(show det CarrierIndex x.1.val = 1 from x.1.property), ← pow_mul] using hd
    exact ⟨hz, by simpa using (inv_eq_iff_mul_eq_one.mpr hA).symm,
      by simpa using (inv_eq_iff_mul_eq_one.mpr hB).symm⟩
  · rintro ⟨_, hA, hB⟩
    apply Subtype.ext
    apply Prod.ext <;> simp [cover, hA, hB]

/-- The six central phases, with the subgroup operations inherited from U(1). -/
def mu6 : Subgroup Circle where
  carrier := {z | z ^ 6 = 1}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb; simp_all [mul_pow]
  inv_mem' := by intro a ha; simp_all [inv_pow]

def kernelPhase : cover.ker →* mu6 where
  toFun x := ⟨x.val.2.2, ((mem_cover_kernel x.val).mp x.property).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem kernelPhase_bijective : Function.Bijective kernelPhase := by
  constructor
  · intro x y h
    have hz : x.val.2.2 = y.val.2.2 := congrArg Subtype.val h
    have hx := (mem_cover_kernel x.val).mp x.property
    have hy := (mem_cover_kernel y.val).mp y.property
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext; rw [hx.2.1, hy.2.1, hz]
    · apply Prod.ext
      · apply Subtype.ext; rw [hx.2.2, hy.2.2, hz]
      · exact hz
  · intro z
    let A : SU CarrierIndex := ⟨scalar CarrierIndex (z.val ^ 2)⁻¹, by
      change det CarrierIndex _ = 1
      simpa [← pow_mul] using congrArg Inv.inv z.property⟩
    let B : SU FrameIndex := ⟨scalar FrameIndex (z.val ^ 3)⁻¹, by
      change det FrameIndex _ = 1
      simpa [← pow_mul] using congrArg Inv.inv z.property⟩
    refine ⟨⟨(A, B, z.val), (mem_cover_kernel _).mpr ⟨z.property, rfl, rfl⟩⟩, rfl⟩

def kernelEquivMu6 : cover.ker ≃* mu6 := MulEquiv.ofBijective kernelPhase kernelPhase_bijective


/-- A specified primitive sixth root fixes the generator convention. -/
def zeta : Circle := Circle.exp (2 * Real.pi / 6)

theorem coe_zeta : (zeta : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 6) := by
  rw [zeta, Circle.coe_exp]
  push_cast
  congr 1
  ring

theorem zeta_primitive : IsPrimitiveRoot zeta 6 := by
  apply (IsPrimitiveRoot.map_iff_of_injective (f := Circle.coeHom) Circle.coe_injective).mp
  change IsPrimitiveRoot (zeta : ℂ) 6
  rw [coe_zeta]
  exact Complex.isPrimitiveRoot_exp 6 (by decide)

theorem mu6_eq_zpowers : mu6 = Subgroup.zpowers zeta := by
  ext z
  constructor
  · intro hz
    have hz' : (z : ℂ) ^ 6 = 1 := congrArg Circle.coeHom hz
    obtain ⟨i, _, hi⟩ := (zeta_primitive.map_of_injective (f := Circle.coeHom) Circle.coe_injective).eq_pow_of_pow_eq_one hz'
    refine ⟨(i : ℤ), ?_⟩
    change zeta ^ (i : ℤ) = z
    rw [zpow_natCast]
    exact Circle.coe_injective (by simpa using hi)
  · rintro ⟨i, rfl⟩
    change (zeta ^ i) ^ 6 = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm i, zpow_mul, zpow_natCast,
      zeta_primitive.pow_eq_one, one_zpow]

/-- An actual group isomorphism with the cyclic group of order six. -/
def z6EquivMu6 : Multiplicative (ZMod 6) ≃* mu6 :=
  zmodMulEquivOfGenerator (g := (⟨zeta, zeta_primitive.pow_eq_one⟩ : mu6))
    (by
      intro z
      have hz : z.val ∈ Subgroup.zpowers zeta := by rw [← mu6_eq_zpowers]; exact z.property
      obtain ⟨i, hi⟩ := hz
      exact ⟨i, Subtype.ext hi⟩)
    (by
      rw [Nat.card_congr (MulEquiv.subgroupCongr mu6_eq_zpowers).toEquiv,
        Nat.card_zpowers]
      exact zeta_primitive.eq_orderOf.symm)

def kernelEquivZ6 : cover.ker ≃* Multiplicative (ZMod 6) :=
  kernelEquivMu6.trans z6EquivMu6.symm

theorem kernel_card : Nat.card cover.ker = 6 := by
  rw [Nat.card_congr kernelEquivZ6.toEquiv]
  exact Nat.card_zmod 6

/-- Every integer character trivial on this kernel has exponent divisible by six. -/
theorem sixth_root_character_iff (k : ℤ) :
    (∀ z : mu6, z.val ^ k = 1) ↔ (6 : ℤ) ∣ k := by
  constructor
  · intro h
    exact (zeta_primitive.zpow_eq_one_iff_dvd k).mp
      (h ⟨zeta, zeta_primitive.pow_eq_one⟩)
  · rintro ⟨m, rfl⟩ z
    rw [zpow_mul, zpow_ofNat, z.property, one_zpow]

/-- First isomorphism theorem with a proved-surjective covering map. -/
def quotientEquiv : Cover ⧸ cover.ker ≃* DeterminantComparison.Group :=
  QuotientGroup.quotientKerEquivOfSurjective cover cover_surjective

/-- Same quotient, in the paper's determinant-product convention. -/
def productQuotientEquiv : Cover ⧸ cover.ker ≃* ProductGroup :=
  quotientEquiv.trans dualEquiv

end Particles.RankPairQuotient
