import Drk.Papers.NoFreeParameters.GlobalReturnRealization

/-!
First jets of the SAME actual shared successor, calculated by varying its
kernel-section content. The varied whole states retain their carried kernel
and frame. Differentiation here is pointwise in the evaluation argument.

On the compact branch the cubic kernel also gives an explicit finite section
combination for every first jet, so that the literal jet itself can be content
of the existing algebraic whole state. On the noncompact ball, kernel-section
variations are locally analytically admitted; no finite-span membership or
RKHS-norm differentiability of their first jets is asserted.

These results connect the constructed successor to its faithful first-jet
carrier. They do not establish that every solution of the full DRK datum uses
this shared-return construction.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ActualSuccessorJets

open Matrix GlobalReturnSuccessor GlobalReturnRealization KernelJetCarrier KernelSectionTransport
open Filter Topology

/-- Insert one actual kernel section as additional content of the existing
carried-frame state. No new successor or kernel output is defined. -/
-- Review role: SUPPORT | ActualSuccessorJets.kernelSectionState
def kernelSectionState (compact : Bool) (δ : ℂ) (ν w : Vec) : State compact Unit where
  kernelIn := kernel compact 3
  phase := δ
  direction := ν
  content := fun _ => ⟨kernelSection compact 3 w, Submodule.subset_span ⟨w, rfl⟩⟩

/-- Kernel-section labels can vary while the SAME carried kernel and
compatible frame keep the whole state admitted by the existing action. -/
-- Review role: BRIDGE | ActualSuccessorJets.kernelSectionState_admitted
theorem kernelSectionState_admitted (compact : Bool) (δ : ℂ) (ν : Vec)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1) (w : Vec) :
    Admitted compact Unit δ ν (kernelSectionState compact δ ν w) :=
  ⟨rfl, ⟨hδ, hν⟩, rfl⟩

/-- Differentiate the content of the ACTUAL whole-state successor under a
kernel-label variation. Both signs produce the same complete first-jet action
J(v) ↦ J(Qv); no output formula or jet-response formula is supplied. -/
-- Review role: BRIDGE | ActualSuccessorJets.successor_kernelSection_derivative
theorem successor_kernelSection_derivative (compact : Bool) (δ : ℂ) (ν v z : Vec) :
    HasDerivAt (fun t : ℝ =>
      (((proposal compact Unit δ ν).successor
        (kernelSectionState compact δ ν (t • v))).content () : Section) z)
      (jet 3 ((sharedReturn δ ν).mulVec v) z) 0 := by
  change HasDerivAt
    (fun t : ℝ => kernel compact 3 ((sharedReturn δ ν).conjTranspose.mulVec z) (t • v))
    (jet 3 ((sharedReturn δ ν).mulVec v) z) 0
  simpa only [jet, overlap_adjoint] using
    kernel_first_derivative compact 3 ((sharedReturn δ ν).conjTranspose.mulVec z) v

/-- The actual derivative values uniquely identify their finite carrier
matrix. Any second matrix describing these same first responses is the
existing shared return, by derivative uniqueness and faithful kernel jets. -/
-- Review role: BRIDGE | ActualSuccessorJets.successor_derivative_matrix_unique
theorem successor_derivative_matrix_unique (compact : Bool) (δ : ℂ) (ν : Vec)
    (R : Matrix (Fin 2) (Fin 2) ℂ)
    (hR : ∀ v z : Vec, HasDerivAt (fun t : ℝ =>
      (((proposal compact Unit δ ν).successor
        (kernelSectionState compact δ ν (t • v))).content () : Section) z)
      (jet 3 (R.mulVec v) z) 0) : R = sharedReturn δ ν := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  apply jetMap_injective 3 (by norm_num)
  funext z
  exact (hR v z).unique (successor_kernelSection_derivative compact δ ν v z)

private theorem overlap_complex_smul_right (z v : Vec) (c : ℂ) :
    overlap z (c • v) = star c * overlap z v := by
  simp [overlap]
  ring

/-- Four compact cubic sections extract exactly their linear term. This is
a finite algebraic identity, not an assertion about the inverse-polynomial
noncompact kernel. -/
-- Review role: BRIDGE | ActualSuccessorJets.compact_jet_formula
theorem compact_jet_formula (v : Vec) :
    jet 3 v = (1 / 4 : ℂ) •
      (kernelSection true 3 v + Complex.I • kernelSection true 3 (Complex.I • v) -
        kernelSection true 3 ((-1 : ℂ) • v) -
          Complex.I • kernelSection true 3 ((-Complex.I) • v)) := by
  ext z
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul,
    kernelSection, kernel, ite_true, jet, overlap_complex_smul_right]
  simp only [star_neg, star_one, Complex.star_def, Complex.conj_I]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Unlike an unsupported noncompact finite-span assertion, compact jet
membership follows from the explicit four-section formula. -/
-- Review role: BRIDGE | ActualSuccessorJets.compact_jet_mem
theorem compact_jet_mem (v : Vec) : jet 3 v ∈ sectionSpan true := by
  have hk (w : Vec) : kernelSection true 3 w ∈ sectionSpan true :=
    Submodule.subset_span ⟨w, rfl⟩
  rw [compact_jet_formula]
  exact (sectionSpan true).smul_mem _
    ((sectionSpan true).sub_mem
      ((sectionSpan true).sub_mem
        ((sectionSpan true).add_mem (hk v)
          ((sectionSpan true).smul_mem _ (hk (Complex.I • v))))
        (hk ((-1 : ℂ) • v)))
      ((sectionSpan true).smul_mem _ (hk ((-Complex.I) • v))))

/-- The literal compact jet is now valid algebraic content of the existing
whole-state type, with the same carried kernel and frame. -/
-- Review role: SUPPORT | ActualSuccessorJets.compactJetState
def compactJetState (δ : ℂ) (ν v : Vec) : State true Unit where
  kernelIn := kernel true 3
  phase := δ
  direction := ν
  content := fun _ => ⟨jet 3 v, compact_jet_mem v⟩

-- Review role: BRIDGE | ActualSuccessorJets.compactJetState_admitted
theorem compactJetState_admitted (δ : ℂ) (ν : Vec)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1) (v : Vec) :
    Admitted true Unit δ ν (compactJetState δ ν v) :=
  ⟨rfl, ⟨hδ, hν⟩, rfl⟩

/-- The actual finite successor carries a literal compact first jet by the
same generated matrix. This is the a=0, b=1 instance of UJ(v)=aJ(v)+bJ(Qv). -/
-- Review role: BRIDGE | ActualSuccessorJets.compact_jet_successor
theorem compact_jet_successor (δ : ℂ) (ν v : Vec) :
    (((proposal true Unit δ ν).successor (compactJetState δ ν v)).content () : Section) =
      jet 3 ((sharedReturn δ ν).mulVec v) := by
  change pullback (sharedReturn δ ν) (jet 3 v) = _
  exact pullback_jet 3 _ v

/-- The mixed response coefficient in this constructed quarter event is
nonzero: b=1 and the calculated shared matrix itself cannot vanish. -/
-- Review role: BRIDGE | ActualSuccessorJets.sharedReturn_nonzero
theorem sharedReturn_nonzero (δ : ℂ) (ν : Vec)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1) :
    sharedReturn δ ν ≠ 0 := by
  intro hz
  have h := sharedReturn_unitary δ ν hδ hν
  rw [hz, conjTranspose_zero, zero_mul] at h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  norm_num at he

section Ball

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H ChartBall ℂ]
    (δ : ℂ) (ν : Vec) (hδ : ‖δ‖ = 1)
    (hν : ∑ i, Complex.normSq (ν i) = 1)
    (hK : ∀ z w : ChartBall, RKHS.kernel H z w 1 = kernel false 3 z.val w.val)

/-- Every in-ball kernel section is an actual RKHS vector, so its whole state
is admitted by the existing ANALYTIC branch. The representative is constructed
as kerFun from the same kernel, not supplied as a separate ha input. -/
-- Review role: BRIDGE | ActualSuccessorJets.ball_kernelSectionState_admitted
theorem ball_kernelSectionState_admitted (w : ChartBall) :
    (analyticDomain false δ ν hδ hν Subtype.val (ballEquiv δ ν hδ hν)
      (ball_coordinates δ ν hδ hν) hK Unit).admitted
      (kernelSectionState false δ ν w.val) := by
  refine ⟨kernelSectionState_admitted false δ ν hδ hν w.val, ?_⟩
  intro _
  refine ⟨RKHS.kerFun H w 1, ?_⟩
  intro x
  rw [RKHS.kerFun_apply, hK]
  rfl

/-- For every tangent vector the actual kernel-section family is analytically
admitted near zero. Together with successor_kernelSection_derivative this is
a pointwise derivative of ACTUAL admitted returns on the noncompact ball. -/
-- Review role: BRIDGE | ActualSuccessorJets.eventually_ball_kernelSectionState_admitted
theorem eventually_ball_kernelSectionState_admitted (v : Vec) :
    ∀ᶠ t : ℝ in 𝓝 0,
      (analyticDomain false δ ν hδ hν Subtype.val (ballEquiv δ ν hδ hν)
        (ball_coordinates δ ν hδ hν) hK Unit).admitted
        (kernelSectionState false δ ν (t • v)) := by
  have hc : ContinuousAt (fun t : ℝ => ∑ i, Complex.normSq ((t • v) i)) 0 := by
    fun_prop
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ∑ i, Complex.normSq ((t • v) i) < 1 :=
    hc.eventually (gt_mem_nhds (by simp))
  filter_upwards [hsmall] with t ht
  exact ball_kernelSectionState_admitted δ ν hδ hν hK ⟨t • v, ht⟩

end Ball
end Drk.FPL.ActualSuccessorJets
