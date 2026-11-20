import Particles.ModeTransport
import Particles.ProductConvention

/-! Exact classification of determinant-comparison transformations which
preserve the full normalized mode construction under the component action.
Compatibility is deduced from reconstructed frame incidence, not supplied. -/
noncomputable section
set_option autoImplicit false
namespace Particles.ModeSymmetry
open Particles.UnitaryTools Particles.AdmittedAction Particles.ModeReconstruction
open Particles.ModeTransport

variable (compact : Bool) (Index : Type*)

/-- Even one reconstructed mode determines the allowable carrier component. -/
theorem split_reconstruct_iff (p : DeterminantComparison.Pair)
    (s t : AdmittedState compact Index) :
    split compact Index p (reconstruct compact Index s) = reconstruct compact Index t ↔
      t = moveState compact Index p.2 s ∧ p.1 = SharedCarrierFrame.carrier p.2 := by
  constructor
  · intro h
    have ht : t = moveState compact Index p.2 s :=
      Subtype.ext (congrArg Data.state h).symm
    refine ⟨ht, ?_⟩
    have hf := congrArg Data.fullFrame h
    change p.1 * fullFrame compact Index s = fullFrame compact Index t at hf
    rw [ht, fullFrame_move] at hf
    exact mul_right_cancel hf
  · rintro ⟨rfl, hp⟩
    have he : p = (SharedCarrierFrame.carrier p.2, p.2) := Prod.ext hp rfl
    rw [he]
    exact split_reconstruct compact Index _ s

theorem split_realized_iff (p : DeterminantComparison.Pair) (m : Mode compact Index) :
    split compact Index p m.val ∈ realized compact Index ↔
      p.1 = SharedCarrierFrame.carrier p.2 := by
  rw [← reconstruct_toState compact Index m]
  constructor
  · rintro ⟨t, ht⟩
    exact ((split_reconstruct_iff compact Index p _ t).mp ht.symm).2
  · intro hp
    exact ⟨moveState compact Index p.2 (toState compact Index m),
      ((split_reconstruct_iff compact Index p _ _).mpr ⟨rfl, hp⟩).symm⟩

/-- A preservation test, expressed on the constructed object rather than on matrices. -/
def PreservesModes (p : DeterminantComparison.Group) : Prop :=
  ∀ m : Mode compact Index, split compact Index p.val m.val ∈ realized compact Index

theorem preserves_iff_shared (p : DeterminantComparison.Group) :
    PreservesModes compact Index p ↔ p ∈ DeterminantComparison.shared.range := by
  rw [DeterminantComparison.in_shared_range_iff]
  constructor
  · intro h
    exact (split_realized_iff compact Index p.val (seed compact Index)).mp (h _)
  · intro hp m
    exact (split_realized_iff compact Index p.val m).mpr hp

/-- Object-defined symmetry subgroup; closure follows from the proved classification. -/
def symmetry : Subgroup DeterminantComparison.Group where
  carrier := PreservesModes compact Index
  one_mem' := (preserves_iff_shared compact Index 1).mpr
    DeterminantComparison.shared.range.one_mem
  mul_mem' := by
    intro p q hp hq
    exact (preserves_iff_shared compact Index (p * q)).mpr
      (DeterminantComparison.shared.range.mul_mem
        ((preserves_iff_shared compact Index p).mp hp)
        ((preserves_iff_shared compact Index q).mp hq))
  inv_mem' := by
    intro p hp
    exact (preserves_iff_shared compact Index p⁻¹).mpr
      (DeterminantComparison.shared.range.inv_mem ((preserves_iff_shared compact Index p).mp hp))

theorem symmetry_eq_shared_range : symmetry compact Index = DeterminantComparison.shared.range := by
  ext p
  exact preserves_iff_shared compact Index p

def symmetryFrame : symmetry compact Index →* U FrameIndex where
  toFun p := p.val.val.2
  map_one' := rfl
  map_mul' _ _ := rfl

theorem symmetryFrame_bijective : Function.Bijective (symmetryFrame compact Index) := by
  constructor
  · intro p q h
    have hp := (DeterminantComparison.in_shared_range_iff p.val).mp
      ((preserves_iff_shared compact Index p.val).mp p.property)
    have hq := (DeterminantComparison.in_shared_range_iff q.val).mp
      ((preserves_iff_shared compact Index q.val).mp q.property)
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (hp.trans ((congrArg SharedCarrierFrame.carrier h).trans hq.symm)) h
  · intro B
    exact ⟨⟨DeterminantComparison.shared B,
      (preserves_iff_shared compact Index _).mpr ⟨B, rfl⟩⟩, rfl⟩

def symmetryEquivU2 : symmetry compact Index ≃* U FrameIndex :=
  MulEquiv.ofBijective (symmetryFrame compact Index) (symmetryFrame_bijective compact Index)

/-- The restricted action uses exactly the component transformation already tested. -/
def act (p : symmetry compact Index) (m : Mode compact Index) : Mode compact Index :=
  ⟨split compact Index p.val.val m.val, p.property m⟩

theorem act_eq_move (p : symmetry compact Index) (m : Mode compact Index) :
    act compact Index p m = move compact Index p.val.val.2 m := by
  apply Subtype.ext
  rw [move_data]
  have hp := (DeterminantComparison.in_shared_range_iff p.val).mp
    ((preserves_iff_shared compact Index p.val).mp p.property)
  exact congrArg (fun q => split compact Index q m.val) (Prod.ext hp rfl)

@[reducible] def symmetryAction : MulAction (symmetry compact Index) (Mode compact Index) where
  smul := act compact Index
  one_smul m := Subtype.ext (split_one compact Index m.val)
  mul_smul p q m := Subtype.ext (split_mul compact Index p.val.val q.val.val m.val)

theorem successor_equivariant (p : symmetry compact Index) (m : Mode compact Index) :
    successor compact Index (act compact Index p m) =
      act compact Index p (successor compact Index m) := by
  simp only [act_eq_move, successor_move]

/-- Because the complete ordered frame is retained, a single mode detects the acting unitary. -/
theorem move_fixes_iff (B : U FrameIndex) (m : Mode compact Index) :
    move compact Index B m = m ↔ B = 1 := by
  constructor
  · intro h
    have hf := congrArg (fun x : Mode compact Index => x.val.frame) h
    change (move compact Index B m).val.frame = m.val.frame at hf
    rw [move_data] at hf
    change B * m.val.frame = m.val.frame at hf
    exact mul_right_cancel (hf.trans (one_mul m.val.frame).symm)
  · rintro rfl
    exact move_one compact Index m

/-- Outside the derived subgroup every full mode fails the reconstruction test. -/
theorem rejected_everywhere (p : DeterminantComparison.Group)
    (hp : p ∉ symmetry compact Index) (m : Mode compact Index) :
    split compact Index p.val m.val ∉ realized compact Index := by
  intro hm
  have he := (split_realized_iff compact Index p.val m).mp hm
  apply hp
  exact (preserves_iff_shared compact Index p).mpr
    ((DeterminantComparison.in_shared_range_iff p).mpr he)

theorem comparison_group_does_not_act_fully :
    ¬ ∀ p : DeterminantComparison.Group, PreservesModes compact Index p := by
  intro h
  apply Particles.ProductConvention.shared_not_surjective
  intro p
  exact (preserves_iff_shared compact Index p).mp (h p)

/-- The same exact criterion in the paper's determinant-product convention. -/
theorem product_preserves_iff (p : DeterminantComparison.ProductGroup) :
    PreservesModes compact Index (DeterminantComparison.dualEquiv.symm p) ↔
      p.val.1 = SharedCarrierFrame.carrier (conjugate FrameIndex p.val.2) := by
  rw [preserves_iff_shared, DeterminantComparison.in_shared_range_iff]
  rfl

end Particles.ModeSymmetry
