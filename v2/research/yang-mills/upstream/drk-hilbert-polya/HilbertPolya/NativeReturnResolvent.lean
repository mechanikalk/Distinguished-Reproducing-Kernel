import HilbertPolya.NativeMatchingNecessity

/-!
The spectral pencil of the actual DRK section return. The operator acts on the
entire algebraic span of the kernel sections retained by the state. Its fourth
power is derived from the admitted state's calculated tangent return, rather
than imposed as a spectral condition. The resulting polynomial inverse is an
algebraic resolvent on that span; no completion or arithmetic identification is
asserted here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace HilbertPolya.NativeReturnResolvent

open Matrix Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor
  Drk.FPL.KernelSectionTransport Drk.FPL.CarriedAnchorFrame
  Drk.FPL.KernelJetCarrier Drk.FPL.ReproductiveSpecificationSymmetry

variable {compact : Bool} {Index : Type*}

/-- The same linear section transport used in the actual produced content. -/
def returnOperator (s : State compact Index) :
    sectionSpan compact →ₗ[ℂ] sectionSpan compact where
  toFun := sectionTransport compact (stateGenerator s)
  map_add' f g := by apply Subtype.ext; rfl
  map_smul' a f := by apply Subtype.ext; rfl

theorem returnOperator_content (s : State compact Index) (i : Index) :
    returnOperator s (s.content i) =
      ((gluedProposal compact Index).successor s).content i := rfl

/-- Its action on every generating section is the calculated label return. -/
theorem returnOperator_kernelSection (s : State compact Index) (w : Vec) :
    ((returnOperator s
      ⟨kernelSection compact 3 w, Submodule.subset_span ⟨w, rfl⟩⟩) : Section) =
      kernelSection compact 3 ((stateGenerator s).mulVec w) := by
  exact pullback_section compact 3 (stateGenerator s) w

/-- The state-dependent construction keeps this same operator at the next event. -/
theorem returnOperator_regenerated (s : State compact Index)
    (hs : GluedAdmitted compact Index s) :
    returnOperator ((gluedProposal compact Index).successor s) = returnOperator s := by
  apply LinearMap.ext
  intro f
  change sectionTransport compact
    (stateGenerator ((gluedProposal compact Index).successor s)) f =
    sectionTransport compact (stateGenerator s) f
  rw [glued_actual_successor, glued_generator compact Index hs]

/-- The actual generator is the canonical quarter turn written in the state's
calculated carried frame. This is a coordinate identity, with no spectral input. -/
theorem stateGenerator_eq_frame_quarter (s : State compact Index) :
    stateGenerator s = frame s.phase s.direction *
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
      (frame s.phase s.direction).conjTranspose := by
  rw [stateGenerator, tangentGenerator_eq_pairBlock]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Drk.FPL.CommutatorSelection.pairBlock, frame,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem sectionTransport_comp
    (U V : Matrix (Fin 2) (Fin 2) ℂ) (f : sectionSpan compact) :
    sectionTransport compact U (sectionTransport compact V f) =
      sectionTransport compact (U * V) f := by
  apply Subtype.ext
  funext z
  change (f : Section) (V.conjTranspose.mulVec (U.conjTranspose.mulVec z)) =
    (f : Section) ((U * V).conjTranspose.mulVec z)
  rw [mulVec_mulVec, conjTranspose_mul]

/-- Transport by the calculated frame intertwines the canonical quarter turn
with this admitted state's actual reproductive section return. -/
theorem returnOperator_frame_intertwining (s : State compact Index)
    (hs : GluedAdmitted compact Index s) (f : sectionSpan compact) :
    returnOperator s (sectionTransport compact (frame s.phase s.direction) f) =
      sectionTransport compact (frame s.phase s.direction)
        (sectionTransport compact !![0, 1; -1, 0] f) := by
  change sectionTransport compact (stateGenerator s)
    (sectionTransport compact (frame s.phase s.direction) f) = _
  rw [sectionTransport_comp, sectionTransport_comp, stateGenerator_eq_frame_quarter]
  have hF := frame_unitary hs.2.1 hs.2.2
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hF, Matrix.mul_one]

/-- The frame transport cannot erase a nonzero section because its adjoint is
an actual two-sided inverse on the same section span. -/
theorem frame_transport_ne_zero (s : State compact Index)
    (hs : GluedAdmitted compact Index s) (f : sectionSpan compact) (hf : f ≠ 0) :
    sectionTransport compact (frame s.phase s.direction) f ≠ 0 := by
  intro h
  have hF := frame_unitary hs.2.1 hs.2.2
  have hF' := mul_eq_one_comm.mp hF
  have hi := sectionTransport_inverse compact
    (frame s.phase s.direction).conjTranspose (by simpa using hF') f
  rw [Matrix.conjTranspose_conjTranspose, h] at hi
  apply hf
  simpa [sectionTransport] using hi.symm

theorem returnOperator_twice (s : State compact Index)
    (hs : GluedAdmitted compact Index s) (f : sectionSpan compact) :
    returnOperator s (returnOperator s f) = sectionTransport compact (-1) f := by
  apply Subtype.ext
  funext z
  change (f : Section) ((stateGenerator s).conjTranspose.mulVec
    ((stateGenerator s).conjTranspose.mulVec z)) =
    (f : Section) ((-1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose.mulVec z)
  rw [mulVec_mulVec, ← conjTranspose_mul]
  rw [show stateGenerator s * stateGenerator s = -1 from
    tangentGenerator_square hs.2.1 hs.2.2]

/-- Fourth-order closure holds on every retained kernel-span section. -/
theorem returnOperator_fourth (s : State compact Index)
    (hs : GluedAdmitted compact Index s) (f : sectionSpan compact) :
    returnOperator s (returnOperator s (returnOperator s (returnOperator s f))) = f := by
  rw [returnOperator_twice s hs, returnOperator_twice s hs]
  apply Subtype.ext
  funext z
  simp [sectionTransport, pullback, neg_mulVec]

/-- The mismatch for a one-event eigenmatching multiplier. -/
def pencil (s : State compact Index) (z : ℂ) (f : sectionSpan compact) :
    sectionSpan compact := z • f - returnOperator s f

/-- The polynomial numerator forced by the four consecutive actual returns. -/
def numerator (s : State compact Index) (z : ℂ) (f : sectionSpan compact) :
    sectionSpan compact :=
  z ^ 3 • f + z ^ 2 • returnOperator s f +
    z • returnOperator s (returnOperator s f) +
    returnOperator s (returnOperator s (returnOperator s f))

theorem pencil_smul (s : State compact Index) (z a : ℂ) (f : sectionSpan compact) :
    pencil s z (a • f) = a • pencil s z f := by
  simp only [pencil, map_smul]
  module

/-- The native matching polynomial, obtained by multiplying the actual pencil. -/
def matchingPolynomial (z : ℂ) : ℂ := z ^ 4 - 1

theorem pencil_numerator (s : State compact Index)
    (hs : GluedAdmitted compact Index s) (z : ℂ) (f : sectionSpan compact) :
    pencil s z (numerator s z f) = matchingPolynomial z • f := by
  simp only [pencil, numerator, map_add, map_smul, returnOperator_fourth s hs,
    matchingPolynomial]
  module

theorem numerator_pencil (s : State compact Index)
    (hs : GluedAdmitted compact Index s) (z : ℂ) (f : sectionSpan compact) :
    numerator s z (pencil s z f) = matchingPolynomial z • f := by
  simp only [pencil, numerator, map_sub, map_smul, returnOperator_fourth s hs,
    matchingPolynomial]
  module

/-- Algebraic inverse of the actual section-return pencil off the cycle roots. -/
def resolvent (s : State compact Index) (z : ℂ) (f : sectionSpan compact) :
    sectionSpan compact := (matchingPolynomial z)⁻¹ • numerator s z f

theorem pencil_resolvent (s : State compact Index)
    (hs : GluedAdmitted compact Index s) (z : ℂ)
    (hz : matchingPolynomial z ≠ 0) (f : sectionSpan compact) :
    pencil s z (resolvent s z f) = f := by
  rw [resolvent, pencil_smul, pencil_numerator s hs, smul_smul]
  simp [hz]

theorem resolvent_pencil (s : State compact Index)
    (hs : GluedAdmitted compact Index s) (z : ℂ)
    (hz : matchingPolynomial z ≠ 0) (f : sectionSpan compact) :
    resolvent s z (pencil s z f) = f := by
  rw [resolvent, numerator_pencil s hs, smul_smul]
  simp [hz]

/-- A nonzero section satisfying one-event spectral matching requires the
native matching polynomial to vanish. The order-four law is supplied by
admission and the actual return construction, not by an additional premise. -/
theorem matchingPolynomial_zero_of_eigenmatching (s : State compact Index)
    (hs : GluedAdmitted compact Index s) (z : ℂ) (f : sectionSpan compact)
    (hf : f ≠ 0) (hmatch : returnOperator s f = z • f) :
    matchingPolynomial z = 0 := by
  have hp : pencil s z f = 0 := by simp [pencil, hmatch]
  have h := numerator_pencil s hs z f
  rw [hp] at h
  have hz : matchingPolynomial z • f = 0 := by
    simpa [numerator] using h.symm
  exact (smul_eq_zero.mp hz).resolve_right hf

theorem eigenmatching_fourth_power (s : State compact Index)
    (hs : GluedAdmitted compact Index s) (z : ℂ) (f : sectionSpan compact)
    (hf : f ≠ 0) (hmatch : returnOperator s f = z • f) : z ^ 4 = 1 := by
  exact sub_eq_zero.mp (matchingPolynomial_zero_of_eigenmatching s hs z f hf hmatch)

/-- An eigenmatching comparison imposed on a specified actual output must use
one of the roots of the polynomial calculated above. -/
theorem specified_eigenmatching_polynomial_zero
    {s t : State compact Index} {k : Kernel} (hspec : Specification s (k, t))
    (i : Index) (z : ℂ) (hf : s.content i ≠ 0)
    (hmatch : t.content i = z • s.content i) : matchingPolynomial z = 0 := by
  have ht := congrArg Prod.snd (output_unique hspec (actual_output_satisfies hspec.1))
  change t = (gluedProposal compact Index).successor s at ht
  apply matchingPolynomial_zero_of_eigenmatching s hspec.1 z (s.content i) hf
  rw [returnOperator_content, ← ht]
  exact hmatch

end HilbertPolya.NativeReturnResolvent
