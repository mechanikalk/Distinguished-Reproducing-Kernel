import NativeJointSourceModel
import Drk.Papers.NoFreeParameters.ReproductiveSpecificationSymmetry

/-! The ordinary interpretation of the literal joint sentence has exactly the
source Specification, including its one shared companion and all finite
presentations. This is a semantic equivalence, not proof-checker acceptance. -/
noncomputable section
namespace Concise.NativeJointRelationModel
open NativeSectionRows NativeJointSourceModel
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
open Drk.FPL.KernelJetCarrier Drk.FPL.CommutatorSelection
open Drk.FPL.GeneratedSectionPresentations Drk.FPL.ReproductiveSpecificationSymmetry

/-- Literal coordinates of pairBlock plus its trace times the identity. -/
def applyReturn (u v z : Point) : Point :=
  let a := u.1 * star v.1 - v.1 * star u.1
  let b := u.1 * star v.2 - v.1 * star u.2
  let c := u.2 * star v.1 - v.2 * star u.1
  let d := u.2 * star v.2 - v.2 * star u.2
  ((a + (a + d)) * z.1 + b * z.2, c * z.1 + (d + (a + d)) * z.2)

theorem applyReturn_eq (u v z : Point) :
    applyReturn u v z = pairOf ((tangentGenerator (pointOf u) (pointOf v)).mulVec (pointOf z)) := by
  apply Prod.ext <;>
    simp [applyReturn, pairOf, pointOf, tangentGenerator, pairBlock, Matrix.mulVec,
      dotProduct, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

theorem pointOf_applyReturn (u v z : Point) :
    pointOf (applyReturn u v z) =
      (tangentGenerator (pointOf u) (pointOf v)).mulVec (pointOf z) := by
  rw [applyReturn_eq, pointOf_pairOf]

def rowsSection (compact : Bool) (rows : List Row) : RawSection :=
  fun z => evalRows compact rows (pointOf z)

def movedRowsSection (compact : Bool) (u v : Point) (rows : List Row) : RawSection :=
  fun z => rows.foldr (fun row acc => row.1 *
    kernel compact 3 (pointOf z) (pointOf (applyReturn u v row.2)) + acc) 0

theorem movedRowsSection_eq (compact : Bool) (u v : Point) (rows : List Row) :
    movedRowsSection compact u v rows = fun z =>
      (pairSumWith (fun w => kernelSection compact 3
        ((tangentGenerator (pointOf u) (pointOf v)).mulVec (pointOf w))) rows) (pointOf z) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    funext z
    have hz := congrFun ih z
    simpa only [movedRowsSection, pairSumWith, List.foldr_cons, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, kernelSection, pointOf_applyReturn] using
      congrArg (fun x => row.1 * kernel compact 3 (pointOf z)
        ((tangentGenerator (pointOf u) (pointOf v)).mulVec (pointOf row.2)) + x) hz

theorem section_readout_injective {f g : Section}
    (h : (fun z => f (pointOf z)) = (fun z => g (pointOf z))) : f = g := by
  funext z
  have hz := congrFun h (pairOf z)
  simpa only [pointOf_pairOf] using hz

/-- Every list presentation is quantified, with no preferred expansion. -/
theorem all_rows_iff (compact : Bool) (f : sectionSpan compact) (g : Section) (u v : Point) :
    (∀ rows, (fun z => (f : Section) (pointOf z)) = rowsSection compact rows →
      (fun z => g (pointOf z)) = movedRowsSection compact u v rows) ↔
    ∀ p : Expansion compact f, g = Finsupp.linearCombination ℂ
      (fun w => kernelSection compact 3
        ((tangentGenerator (pointOf u) (pointOf v)).mulVec w)) p.val := by
  let atoms : Point → Section := fun w => kernelSection compact 3
    ((tangentGenerator (pointOf u) (pointOf v)).mulVec (pointOf w))
  have bridge := all_pair_rows_iff_all_expansions compact f atoms g
  simp only [atoms, pointOf_pairOf] at bridge
  constructor
  · intro h p
    have hp := bridge.mp (fun rows hf => ?_) p
    · exact hp.symm
    · have he := h rows (funext hf)
      rw [movedRowsSection_eq] at he
      exact (section_readout_injective he).symm
  · intro h rows hf
    have he := bridge.mpr (fun p => (h p).symm) rows (congrFun hf)
    rw [movedRowsSection_eq]
    exact congrArg (fun k : Section => fun z => k (pointOf z)) he.symm

def Companion (δ : ℂ) (u v : Point) : Prop :=
  star u.1 * v.1 + star u.2 * v.2 = 0 ∧ u.1 * v.2 - u.2 * v.1 = δ

theorem companion_iff (δ : ℂ) (u v : Point) :
    Companion δ u v ↔ NativeCompanionMeaning.CompanionRelation δ (pointOf u) (pointOf v) := by
  simp only [Companion, NativeCompanionMeaning.CompanionRelation, pointOf,
    Fin.sum_univ_two, Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [mul_comm u.2 v.1]

def OutputFields {Index : Type*} (compact : Bool) (s : RawState Index)
    (y : RawOutput Index) (v : Point) : Prop :=
  y.1 = (fun z w => s.1 (applyReturn s.2.2.1 v z) (applyReturn s.2.2.1 v w)) ∧
  y.2.1 = y.1 ∧ y.2.2.1 = s.2.1 ∧
  y.2.2.2.1 = applyReturn s.2.2.1 v s.2.2.1 ∧
  ∀ i rows, s.2.2.2 i = rowsSection compact rows →
    y.2.2.2.2 i = movedRowsSection compact s.2.2.1 v rows

def Relation {Index : Type*} (compact : Bool) (s : RawState Index)
    (y : RawOutput Index) : Prop :=
  NativeJointSourceModel.Generated compact y.2 ∧ Admitted compact s ∧
    ∃ v, Companion s.2.1 s.2.2.1 v ∧ OutputFields compact s y v

end Concise.NativeJointRelationModel
