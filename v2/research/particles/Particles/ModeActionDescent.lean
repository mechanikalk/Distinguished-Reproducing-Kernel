import Particles.ModeOrbit

/-! The constructed compact orbit detects the comparison group faithfully.
Consequently its covering action has exactly the already computed Z/6Z kernel,
not a potentially larger ineffective subgroup. -/
noncomputable section
set_option autoImplicit false
namespace Particles.ModeActionDescent
open Particles.UnitaryTools Particles.ModeReconstruction
open Particles.DeterminantComparison Particles.RankPairQuotient

variable (Index : Type*)

/-- Keeping both complete frames makes the comparison action free. -/
theorem act_fixes_iff (p : DeterminantComparison.Group) (m : ModeOrbit.Orbit Index) :
    ModeOrbit.act Index p m = m ↔ p = 1 := by
  constructor
  · intro h
    have hf := congrArg (fun x : ModeOrbit.Orbit Index => x.val.frame) h
    change (ModeOrbit.act Index p m).val.frame = m.val.frame at hf
    rw [ModeOrbit.act_data] at hf
    change p.val.2 * m.val.frame = m.val.frame at hf
    have hB : p.val.2 = 1 := mul_right_cancel (hf.trans (one_mul _).symm)
    have hH := congrArg (fun x : ModeOrbit.Orbit Index => x.val.fullFrame) h
    change (ModeOrbit.act Index p m).val.fullFrame = m.val.fullFrame at hH
    rw [ModeOrbit.act_data] at hH
    change p.val.1 * m.val.fullFrame = m.val.fullFrame at hH
    have hA : p.val.1 = 1 := mul_right_cancel (hH.trans (one_mul _).symm)
    exact Subtype.ext (Prod.ext hA hB)
  · rintro rfl
    exact ModeOrbit.act_one Index m

theorem action_faithful (p q : DeterminantComparison.Group)
    (h : ∀ m, ModeOrbit.act Index p m = ModeOrbit.act Index q m) : p = q := by
  let m := ModeOrbit.includeNormalized Index (seed true Index)
  have he : ModeOrbit.act Index (q⁻¹ * p) m = m := by
    rw [ModeOrbit.act_mul, h, ← ModeOrbit.act_mul, inv_mul_cancel, ModeOrbit.act_one]
  exact (inv_mul_eq_one.mp ((act_fixes_iff Index _ m).mp he)).symm

def productAct (p : ProductGroup) (m : ModeOrbit.Orbit Index) : ModeOrbit.Orbit Index :=
  ModeOrbit.act Index (dualEquiv.symm p) m

@[reducible] def productAction : MulAction ProductGroup (ModeOrbit.Orbit Index) where
  smul := productAct Index
  one_smul m := by
    change ModeOrbit.act Index (dualEquiv.symm 1) m = m
    rw [map_one, ModeOrbit.act_one]
  mul_smul p q m := by
    change ModeOrbit.act Index (dualEquiv.symm (p * q)) m =
      ModeOrbit.act Index (dualEquiv.symm p) (ModeOrbit.act Index (dualEquiv.symm q) m)
    rw [map_mul, ModeOrbit.act_mul]

theorem productAct_fixes_iff (p : ProductGroup) (m : ModeOrbit.Orbit Index) :
    productAct Index p m = m ↔ p = 1 := by
  change ModeOrbit.act Index (dualEquiv.symm p) m = m ↔ _
  rw [act_fixes_iff, map_eq_one_iff _ dualEquiv.symm.injective]

def coverAct (x : Cover) (m : ModeOrbit.Orbit Index) : ModeOrbit.Orbit Index :=
  ModeOrbit.act Index (cover x) m

@[reducible] def coveringAction : MulAction Cover (ModeOrbit.Orbit Index) where
  smul := coverAct Index
  one_smul m := by
    change ModeOrbit.act Index (cover 1) m = m
    rw [map_one, ModeOrbit.act_one]
  mul_smul x y m := by
    change ModeOrbit.act Index (cover (x * y)) m =
      ModeOrbit.act Index (cover x) (ModeOrbit.act Index (cover y) m)
    rw [map_mul, ModeOrbit.act_mul]

theorem coverAct_fixes_iff (x : Cover) (m : ModeOrbit.Orbit Index) :
    coverAct Index x m = m ↔ x ∈ cover.ker :=
  act_fixes_iff Index (cover x) m

def productCoverAct (x : Cover) (m : ModeOrbit.Orbit Index) : ModeOrbit.Orbit Index :=
  productAct Index (ProductConvention.productCover x) m

@[reducible] def productCoveringAction : MulAction Cover (ModeOrbit.Orbit Index) where
  smul := productCoverAct Index
  one_smul m := by
    change ModeOrbit.act Index (dualEquiv.symm (ProductConvention.productCover 1)) m = m
    rw [map_one, map_one, ModeOrbit.act_one]
  mul_smul x y m := by
    change ModeOrbit.act Index (dualEquiv.symm (ProductConvention.productCover (x * y))) m =
      ModeOrbit.act Index (dualEquiv.symm (ProductConvention.productCover x))
        (ModeOrbit.act Index (dualEquiv.symm (ProductConvention.productCover y)) m)
    rw [map_mul, map_mul, ModeOrbit.act_mul]

/-- The standard product-convention cover has exactly the same ineffective subgroup. -/
theorem productCoverAct_fixes_iff (x : Cover) (m : ModeOrbit.Orbit Index) :
    productCoverAct Index x m = m ↔ x ∈ cover.ker := by
  change productAct Index (ProductConvention.productCover x) m = m ↔ _
  rw [productAct_fixes_iff]
  change x ∈ ProductConvention.productCover.ker ↔ _
  rw [ProductConvention.product_kernel_eq]

/-- This subgroup is determined by the constructed action on all orbit modes. -/
def actionKernel : Subgroup Cover :=
  { cover.ker with
    carrier := {x | ∀ m : ModeOrbit.Orbit Index, coverAct Index x m = m}
    one_mem' := by intro m; exact (coverAct_fixes_iff Index 1 m).mpr cover.ker.one_mem
    mul_mem' := by
      intro x y hx hy m
      exact (coverAct_fixes_iff Index (x * y) m).mpr
        (cover.ker.mul_mem ((coverAct_fixes_iff Index x m).mp (hx m))
          ((coverAct_fixes_iff Index y m).mp (hy m)))
    inv_mem' := by
      intro x hx m
      exact (coverAct_fixes_iff Index x⁻¹ m).mpr
        (cover.ker.inv_mem ((coverAct_fixes_iff Index x m).mp (hx m))) }

theorem actionKernel_eq : actionKernel Index = cover.ker := by
  ext x
  constructor
  · intro hx
    exact (coverAct_fixes_iff Index x
      (ModeOrbit.includeNormalized Index (seed true Index))).mp (hx _)
  · intro hx m
    exact (coverAct_fixes_iff Index x m).mpr hx

def actionKernelEquivZ6 : actionKernel Index ≃* Multiplicative (ZMod 6) :=
  (MulEquiv.subgroupCongr (actionKernel_eq Index)).trans kernelEquivZ6

def quotientAct (q : Cover ⧸ cover.ker) (m : ModeOrbit.Orbit Index) : ModeOrbit.Orbit Index :=
  ModeOrbit.act Index (quotientEquiv q) m

@[reducible] def quotientAction : MulAction (Cover ⧸ cover.ker) (ModeOrbit.Orbit Index) where
  smul := quotientAct Index
  one_smul m := by
    change ModeOrbit.act Index (quotientEquiv 1) m = m
    rw [map_one, ModeOrbit.act_one]
  mul_smul p q m := by
    change ModeOrbit.act Index (quotientEquiv (p * q)) m =
      ModeOrbit.act Index (quotientEquiv p) (ModeOrbit.act Index (quotientEquiv q) m)
    rw [map_mul, ModeOrbit.act_mul]

theorem quotientAct_mk (x : Cover) (m : ModeOrbit.Orbit Index) :
    quotientAct Index (QuotientGroup.mk x) m = coverAct Index x m := rfl

theorem quotientAct_fixes_iff (q : Cover ⧸ cover.ker) (m : ModeOrbit.Orbit Index) :
    quotientAct Index q m = m ↔ q = 1 := by
  change ModeOrbit.act Index (quotientEquiv q) m = m ↔ _
  rw [act_fixes_iff, map_eq_one_iff _ quotientEquiv.injective]

theorem successor_cover_equivariant (x : Cover) (m : ModeOrbit.Orbit Index) :
    ModeOrbit.successor Index (coverAct Index x m) =
      coverAct Index x (ModeOrbit.successor Index m) :=
  ModeOrbit.successor_equivariant Index (cover x) m

end Particles.ModeActionDescent
