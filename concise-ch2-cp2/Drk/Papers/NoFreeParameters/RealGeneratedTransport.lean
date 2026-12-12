import Drk.Papers.NoFreeParameters.CompactKernelParseval
import Drk.Papers.NoFreeParameters.EvaluationQuotientIsotropy
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
Construct a real carrier transport from the calculated images of all
full-valued adjoint sections. Their full real Gram identity identifies the
norm of every finite presentation; dense source and target spans give a
unique onto isometry. No carrier action or value representation is supplied.

At a fixed origin, equality of the ACTUAL origin-section image sets with
the original adjoint insertion range derives preservation of the entire
evaluation nullspace. A normalized coisometry then recovers the quotient
action as E_o ψ(o,v). Both origin-image containments remain concrete section
transport calculations; Gram preservation alone does not imply them. The
construction uses arbitrary real Hilbert value spaces and selects no scalar
field or dimension. It does not identify these data for an arbitrary H/O
realization or infer transport from abstract limit uniqueness.
-/

noncomputable section
namespace Drk.FPL.RealGeneratedTransport

open scoped InnerProductSpace

variable {X H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

-- Review role: SUPPORT | RealGeneratedTransport.adjointSection
def adjointSection (E : X → H →L[ℝ] V) (a : X × V) : H := (E a.1).adjoint a.2

omit [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] in
private theorem combination_dense (s : X × V → H)
    (hd : Dense (Submodule.span ℝ (Set.range s) : Set H)) :
    DenseRange (Finsupp.linearCombination ℝ s) := by
  change Dense (LinearMap.range (Finsupp.linearCombination ℝ s) : Set H)
  simpa only [Finsupp.range_linearCombination] using hd

private theorem combinations_inner (E : X → H →L[ℝ] V) (ψ : X × V → H)
    (hGram : ∀ a b, ⟪ψ a, ψ b⟫_ℝ = ⟪adjointSection E a, adjointSection E b⟫_ℝ)
    (c d : (X × V) →₀ ℝ) :
    ⟪Finsupp.linearCombination ℝ ψ c, Finsupp.linearCombination ℝ ψ d⟫_ℝ =
      ⟪Finsupp.linearCombination ℝ (adjointSection E) c,
        Finsupp.linearCombination ℝ (adjointSection E) d⟫_ℝ := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
    real_inner_smul_left, inner_smul_right, hGram]

private theorem combinations_norm (E : X → H →L[ℝ] V) (ψ : X × V → H)
    (hGram : ∀ a b, ⟪ψ a, ψ b⟫_ℝ = ⟪adjointSection E a, adjointSection E b⟫_ℝ)
    (c : (X × V) →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ ψ c‖ =
      ‖Finsupp.linearCombination ℝ (adjointSection E) c‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, combinations_inner E ψ hGram]

variable (E : X → H →L[ℝ] V)
    (hseparate : ∀ u, (∀ x, E x u = 0) → u = 0)
    (ψ : X × V → H)
    (hGram : ∀ a b, ⟪ψ a, ψ b⟫_ℝ = ⟪adjointSection E a, adjointSection E b⟫_ℝ)
    (hDense : Dense (Submodule.span ℝ (Set.range ψ) : Set H))

include hseparate in
private theorem source_dense : DenseRange (Finsupp.linearCombination ℝ (adjointSection E)) :=
  combination_dense _ (CompactKernelParseval.adjoint_sections_dense E hseparate)

/-- The actual real finite-coefficient construction, with inverse supplied
by dense target coverage rather than an assumed whole-carrier action. -/
-- Review role: SUPPORT | RealGeneratedTransport.transport
def transport : H ≃ₗᵢ[ℝ] H :=
  (LinearEquiv.refl ℝ ((X × V) →₀ ℝ)).extendOfIsometry
    (Finsupp.linearCombination ℝ (adjointSection E)) (Finsupp.linearCombination ℝ ψ)
    (source_dense E hseparate) (combination_dense ψ hDense)
    (combinations_norm E ψ hGram)

/-- One constructed operator acts on every complete finite presentation
with its original real coefficients. -/
-- Review role: MAIN | RealGeneratedTransport.transport_finite_expansion
theorem transport_finite_expansion (c : (X × V) →₀ ℝ) :
    transport E hseparate ψ hGram hDense (Finsupp.linearCombination ℝ (adjointSection E) c) =
      Finsupp.linearCombination ℝ ψ c := by
  exact LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ c

/-- Each full value-vector section has exactly its calculated image. -/
-- Review role: MAIN | RealGeneratedTransport.transport_section
theorem transport_section (x : X) (v : V) :
    transport E hseparate ψ hGram hDense ((E x).adjoint v) = ψ (x,v) := by
  simpa [adjointSection] using transport_finite_expansion E hseparate ψ hGram hDense
    (Finsupp.single (x,v) 1)

/-- Dense actual sections determine the whole operator uniquely. -/
-- Review role: MAIN | RealGeneratedTransport.transport_unique
theorem transport_unique (T : H →L[ℝ] H)
    (hT : ∀ x v, T ((E x).adjoint v) = ψ (x,v)) :
    (transport E hseparate ψ hGram hDense : H →L[ℝ] H) = T := by
  apply ContinuousLinearMap.ext_on (CompactKernelParseval.adjoint_sections_dense E hseparate)
  rintro _ ⟨⟨x,v⟩, rfl⟩
  exact (transport_section E hseparate ψ hGram hDense x v).trans (hT x v).symm

omit ψ hGram hDense in
/-- Identity finite-section data reconstructs the identity carrier action. -/
-- Review role: BRIDGE | RealGeneratedTransport.transport_identity
theorem transport_identity :
    (transport E hseparate (adjointSection E) (fun _ _ => rfl)
      (CompactKernelParseval.adjoint_sections_dense E hseparate) : H →L[ℝ] H) = 1 := by
  exact transport_unique E hseparate (adjointSection E) (fun _ _ => rfl)
    (CompactKernelParseval.adjoint_sections_dense E hseparate) 1 (fun _ _ => rfl)

/-- Both origin-section image containments derive zero-fiber transport.
No action on the value space, scalar category, or finite dimension occurs. -/
-- Review role: MAIN | RealGeneratedTransport.origin_zero_fiber
theorem origin_zero_fiber (o : X)
    (horigin : Set.range (fun v => ψ (o,v)) = Set.range (E o).adjoint) (f : H) :
    E o f = 0 ↔ E o (transport E hseparate ψ hGram hDense f) = 0 := by
  let U := transport E hseparate ψ hGram hDense
  constructor
  · intro hf
    apply ext_inner_left ℝ
    intro w
    rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left]
    obtain ⟨v, hv⟩ : ∃ v, ψ (o,v) = (E o).adjoint w := by
      have hmem : (E o).adjoint w ∈ Set.range (fun v => ψ (o,v)) := by
        rw [horigin]
        exact Set.mem_range_self w
      exact hmem
    rw [← hv, ← transport_section E hseparate ψ hGram hDense]
    change ⟪U ((E o).adjoint v), U f⟫_ℝ = 0
    rw [U.inner_map_map, ContinuousLinearMap.adjoint_inner_left, hf, inner_zero_right]
  · intro hf
    apply ext_inner_left ℝ
    intro v
    rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left]
    obtain ⟨w, hw⟩ : ∃ w, (E o).adjoint w = ψ (o,v) := by
      have hmem : ψ (o,v) ∈ Set.range (E o).adjoint := by
        rw [← horigin]
        exact Set.mem_range_self v
      exact hmem
    rw [← U.inner_map_map ((E o).adjoint v) f]
    change ⟪transport E hseparate ψ hGram hDense ((E o).adjoint v),
      transport E hseparate ψ hGram hDense f⟫_ℝ = 0
    rw [transport_section, ← hw, ContinuousLinearMap.adjoint_inner_left, hf,
      inner_zero_right]

/-- Recover the actual origin-quotient isometry from the constructed
section action. No target value representation is selected. -/
-- Review role: SUPPORT | RealGeneratedTransport.originQuotient
def originQuotient (o : X)
    (hE : (E o).comp (E o).adjoint = 1)
    (horigin : Set.range (fun v => ψ (o,v)) = Set.range (E o).adjoint) : V ≃ₗᵢ[ℝ] V :=
  EvaluationQuotientIsotropy.quotientIsometry E o hE
    (transport E hseparate ψ hGram hDense)
    (origin_zero_fiber E hseparate ψ hGram hDense o horigin)

/-- The recovered value action is an evaluated finite origin-section
image. Its formula is a conclusion of the same construction. -/
-- Review role: MAIN | RealGeneratedTransport.originQuotient_apply
theorem originQuotient_apply (o : X)
    (hE : (E o).comp (E o).adjoint = 1)
    (horigin : Set.range (fun v => ψ (o,v)) = Set.range (E o).adjoint) (v : V) :
    originQuotient E hseparate ψ hGram hDense o hE horigin v = E o (ψ (o,v)) := by
  rw [originQuotient, EvaluationQuotientIsotropy.quotientIsometry_apply, transport_section]

end Drk.FPL.RealGeneratedTransport
