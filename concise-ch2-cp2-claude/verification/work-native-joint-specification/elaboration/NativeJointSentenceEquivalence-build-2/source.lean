import NativeJointSentenceMeaning

/-! Transport from the total lifted interpretation to the ordinary source model.
All carriers, including an empty Index type, are retained exactly. -/
noncomputable section
set_option maxHeartbeats 0
namespace Concise.NativeJointSentenceMeaning
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
open NativeSectionRows NativeJointSourceModel
universe u

@[simp] theorem stateEquiv_kernel (s : LiftedState Index) :
    (stateEquiv Index s).1 = kernelEquiv Index s.1 := rfl
@[simp] theorem stateEquiv_phase (s : LiftedState Index) :
    (stateEquiv Index s).2.1 = s.2.1.down := rfl
@[simp] theorem stateEquiv_direction (s : LiftedState Index) :
    (stateEquiv Index s).2.2.1 = pointEquiv Index s.2.2.1 := rfl
@[simp] theorem stateEquiv_content (s : LiftedState Index) (i : Index) :
    (stateEquiv Index s).2.2.2 i = sectionEquiv Index (s.2.2.2 i) := rfl
@[simp] theorem outputEquiv_kernel (y : LiftedOutput Index) :
    (outputEquiv Index y).1 = kernelEquiv Index y.1 := rfl
@[simp] theorem outputEquiv_state (y : LiftedOutput Index) :
    (outputEquiv Index y).2 = stateEquiv Index y.2 := rfl

@[simp] theorem pointEquiv_return {Index : Type u} (a b z : LiftedPoint Index) :
    pointEquiv Index (literalReturn a b z) =
      NativeJointRelationModel.applyReturn (pointEquiv Index a) (pointEquiv Index b) (pointEquiv Index z) := by
  simp [literalReturn, NativeJointRelationModel.applyReturn, pointEquiv, sub_eq_add_neg] <;> rfl

@[simp] theorem literalKernel_down {Index : Type u} (face : Bool) (z w : LiftedPoint Index) :
    (literalKernel face z w).down = Drk.FPL.KernelJetCarrier.kernel face 3
      (pointOf (pointEquiv Index z)) (pointOf (pointEquiv Index w)) := by
  cases face <;> simp [literalKernel, Drk.FPL.KernelJetCarrier.kernel,
    Drk.FPL.KernelJetCarrier.overlap, pointEquiv, pointOf, Fin.sum_univ_two,
    pow_succ, sub_eq_add_neg] <;> rfl

@[simp] theorem kernelEquiv_literal {Index : Type u} (face : Bool) :
    kernelEquiv Index (literalKernel face) = fun z w =>
      Drk.FPL.KernelJetCarrier.kernel face 3 (pointOf z) (pointOf w) := by
  funext z w
  change (literalKernel face ((pointEquiv Index).symm z) ((pointEquiv Index).symm w)).down = _
  rw [literalKernel_down, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

@[simp] theorem sectionEquiv_rows {Index : Type u} (face : Bool) (rows : List (LiftedRow Index)) :
    sectionEquiv Index (literalRows face rows) =
      NativeJointRelationModel.rowsSection face (rowsEquiv Index rows) := by
  funext z
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    change row.1.down * (literalKernel face ((pointEquiv Index).symm z) row.2).down +
      (literalRows face rows ((pointEquiv Index).symm z)).down =
      row.1.down * Drk.FPL.KernelJetCarrier.kernel face 3 (pointOf z)
        (pointOf (pointEquiv Index row.2)) + _
    rw [literalKernel_down, Equiv.apply_symm_apply]
    congr 1
    exact ih

@[simp] theorem sectionEquiv_movedRows {Index : Type u} (face : Bool)
    (a b : LiftedPoint Index) (rows : List (LiftedRow Index)) :
    sectionEquiv Index (literalMovedRows face a b rows) =
      NativeJointRelationModel.movedRowsSection face (pointEquiv Index a)
        (pointEquiv Index b) (rowsEquiv Index rows) := by
  funext z
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    change row.1.down * (literalKernel face ((pointEquiv Index).symm z)
      (literalReturn a b row.2)).down +
      (literalMovedRows face a b rows ((pointEquiv Index).symm z)).down =
      row.1.down * Drk.FPL.KernelJetCarrier.kernel face 3 (pointOf z)
        (pointOf (NativeJointRelationModel.applyReturn (pointEquiv Index a)
          (pointEquiv Index b) (pointEquiv Index row.2))) + _
    rw [literalKernel_down, Equiv.apply_symm_apply, pointEquiv_return]
    congr 1
    exact ih

@[simp] theorem kernelEquiv_return {Index : Type u} (k : LiftedKernel Index) (a b : LiftedPoint Index) :
    kernelEquiv Index (fun z w => k (literalReturn a b z) (literalReturn a b w)) =
      fun z w => kernelEquiv Index k
        (NativeJointRelationModel.applyReturn (pointEquiv Index a) (pointEquiv Index b) z)
        (NativeJointRelationModel.applyReturn (pointEquiv Index a) (pointEquiv Index b) w) := by
  funext z w
  change (k (literalReturn a b ((pointEquiv Index).symm z))
    (literalReturn a b ((pointEquiv Index).symm w))).down = _
  have hz : literalReturn a b ((pointEquiv Index).symm z) =
      (pointEquiv Index).symm (NativeJointRelationModel.applyReturn (pointEquiv Index a) (pointEquiv Index b) z) := by
    apply (pointEquiv Index).injective
    simp
  have hw : literalReturn a b ((pointEquiv Index).symm w) =
      (pointEquiv Index).symm (NativeJointRelationModel.applyReturn (pointEquiv Index a) (pointEquiv Index b) w) := by
    apply (pointEquiv Index).injective
    simp
  rw [hz, hw]
  rfl

theorem literalGenerated_iff {Index : Type u} (face : Bool) (s : LiftedState Index) :
    LiteralGenerated face s ↔ Generated face (stateEquiv Index s) := by
  constructor
  · intro h i
    obtain ⟨rows, hr⟩ := h i
    refine ⟨rowsEquiv Index rows, ?_⟩
    have he := congrArg (sectionEquiv Index) hr
    rw [sectionEquiv_rows] at he
    exact congrFun he
  · intro h i
    obtain ⟨rows, hr⟩ := h i
    refine ⟨(rowsEquiv Index).symm rows, ?_⟩
    apply (sectionEquiv Index).injective
    rw [sectionEquiv_rows, Equiv.apply_symm_apply]
    exact funext hr

theorem literalAdmitted_iff {Index : Type u} (face : Bool) (s : LiftedState Index) :
    LiteralAdmitted face s ↔ Admitted face (stateEquiv Index s) := by
  constructor
  · rintro ⟨hk, hp, hu⟩
    refine ⟨?_, congrArg ULift.down hp, congrArg ULift.down hu⟩
    simpa only [kernelEquiv_literal] using congrArg (kernelEquiv Index) hk
  · rintro ⟨hk, hp, hu⟩
    refine ⟨?_, ?_, ?_⟩
    · apply (kernelEquiv Index).injective
      simpa only [kernelEquiv_literal] using hk
    · exact ULift.ext _ _ hp
    · exact ULift.ext _ _ hu

theorem literalCompanion_iff {Index : Type u} (s : LiftedState Index) (v : LiftedPoint Index) :
    LiteralCompanion s v ↔ NativeJointRelationModel.Companion
      (stateEquiv Index s).2.1 (stateEquiv Index s).2.2.1 (pointEquiv Index v) := by
  constructor
  · rintro ⟨ho, hd⟩
    refine ⟨congrArg ULift.down ho, ?_⟩
    have he := congrArg ULift.down hd
    simpa only [sub_eq_add_neg] using he
  · rintro ⟨ho, hd⟩
    refine ⟨ULift.ext _ _ ho, ?_⟩
    apply ULift.ext
    simpa only [sub_eq_add_neg] using hd

theorem literalOutputFields_iff {Index : Type u} (face : Bool) (s : LiftedState Index)
    (y : LiftedOutput Index) (v : LiftedPoint Index) :
    LiteralOutputFields face s y v ↔ NativeJointRelationModel.OutputFields face
      (stateEquiv Index s) (outputEquiv Index y) (pointEquiv Index v) := by
  constructor
  · rintro ⟨hk, hi, hp, hd, hc⟩
    refine ⟨?_, congrArg (kernelEquiv Index) hi, congrArg ULift.down hp, ?_, ?_⟩
    · simpa only [kernelEquiv_return] using congrArg (kernelEquiv Index) hk
    · simpa only [pointEquiv_return] using congrArg (pointEquiv Index) hd
    · intro i rows hr
      have hin : s.2.2.2 i = literalRows face ((rowsEquiv Index).symm rows) := by
        apply (sectionEquiv Index).injective
        simpa only [sectionEquiv_rows, Equiv.apply_symm_apply] using hr
      have hout := congrArg (sectionEquiv Index) (hc i ((rowsEquiv Index).symm rows) hin)
      simpa only [sectionEquiv_movedRows, Equiv.apply_symm_apply] using hout
  · rintro ⟨hk, hi, hp, hd, hc⟩
    refine ⟨?_, (kernelEquiv Index).injective hi, ULift.ext _ _ hp, ?_, ?_⟩
    · apply (kernelEquiv Index).injective
      simpa only [kernelEquiv_return] using hk
    · apply (pointEquiv Index).injective
      simpa only [pointEquiv_return] using hd
    · intro i rows hr
      have hin := congrArg (sectionEquiv Index) hr
      rw [sectionEquiv_rows] at hin
      have hout := hc i (rowsEquiv Index rows) hin
      apply (sectionEquiv Index).injective
      simpa only [sectionEquiv_movedRows] using hout

theorem literalRelation_iff {Index : Type u} (face : Bool) (s : LiftedState Index)
    (y : LiftedOutput Index) :
    LiteralRelation face s y ↔ NativeJointRelationModel.Relation face
      (stateEquiv Index s) (outputEquiv Index y) := by
  constructor
  · rintro ⟨hg, ha, v, hv, hy⟩
    exact ⟨(literalGenerated_iff face y.2).mp hg, (literalAdmitted_iff face s).mp ha,
      pointEquiv Index v, (literalCompanion_iff s v).mp hv,
      (literalOutputFields_iff face s y v).mp hy⟩
  · rintro ⟨hg, ha, v, hv, hy⟩
    refine ⟨(literalGenerated_iff face y.2).mpr hg, (literalAdmitted_iff face s).mpr ha,
      (pointEquiv Index).symm v, ?_, ?_⟩
    · apply (literalCompanion_iff s ((pointEquiv Index).symm v)).mpr
      simpa only [Equiv.apply_symm_apply] using hv
    · apply (literalOutputFields_iff face s y ((pointEquiv Index).symm v)).mpr
      simpa only [Equiv.apply_symm_apply] using hy

theorem literalSentence_iff (Index : Type u) :
    LiteralSentence Index ↔ NativeJointRelationModel.Sentence Index := by
  constructor
  · intro h face s hs
    have hg : LiteralGenerated face ((stateEquiv Index).symm s) := by
      apply (literalGenerated_iff face _).mpr
      simpa only [Equiv.apply_symm_apply] using hs.1
    have ha : LiteralAdmitted face ((stateEquiv Index).symm s) := by
      apply (literalAdmitted_iff face _).mpr
      simpa only [Equiv.apply_symm_apply] using hs.2
    obtain ⟨y, hy, hu⟩ := h ⟨face⟩ ((stateEquiv Index).symm s) ⟨hg, ha⟩
    refine ⟨outputEquiv Index y, ?_, ?_⟩
    · simpa only [Equiv.apply_symm_apply] using (literalRelation_iff face _ y).mp hy
    · intro z hz
      have hz' : LiteralRelation face ((stateEquiv Index).symm s) ((outputEquiv Index).symm z) := by
        apply (literalRelation_iff face _ _).mpr
        simpa only [Equiv.apply_symm_apply] using hz
      have he := congrArg (outputEquiv Index) (hu ((outputEquiv Index).symm z) hz')
      simpa only [Equiv.apply_symm_apply] using he
  · intro h face s hs
    obtain ⟨y, hy, hu⟩ := h face.down (stateEquiv Index s)
      ⟨(literalGenerated_iff face.down s).mp hs.1, (literalAdmitted_iff face.down s).mp hs.2⟩
    refine ⟨(outputEquiv Index).symm y, ?_, ?_⟩
    · apply (literalRelation_iff face.down s _).mpr
      simpa only [Equiv.apply_symm_apply] using hy
    · intro z hz
      apply (outputEquiv Index).injective
      simpa only [Equiv.apply_symm_apply] using
        hu (outputEquiv Index z) ((literalRelation_iff face.down s z).mp hz)

end Concise.NativeJointSentenceMeaning
