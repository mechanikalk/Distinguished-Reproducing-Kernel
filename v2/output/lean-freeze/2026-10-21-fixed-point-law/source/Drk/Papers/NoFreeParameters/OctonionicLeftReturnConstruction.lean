import Drk.Papers.NoFreeParameters.OctonionicLeftBoundaryDefect
import Drk.Papers.DistinguishedReproducingKernel.CarriedKernelReturn

/-!
An actual return obstruction for the specified full octonionic LEFT generator
L_z x = (0,z)x and the literal ordered endpoint kernel. Exact kernel return
on strictly interior source labels decodes the full ordered product. Real
scaling extends that readout to every input for any real linear return;
there is no restriction on the locations of the returned labels.

For this same L_z, a radial half-axis diagonal forces gram(z,z)=1. The decoded
bracket identity at (x,L_z y), together with the calculated L_z squared, then
forces the full infinitesimal bracket defect to vanish. The existing Fano
calculation forces z=0, a contradiction. No independent metric, quadratic,
nonzero primitive, invariant line, or bracket-transport premise is supplied.

The final proposal computes its actual first output from the kernel carried
inside the same input state and this state's L_z. Proper carriage and an
admitted transition therefore supply the forbidden exact return, excluding
both a transition and a nonempty reproductive branch of this specified action.
Admission's predecessor clause also excludes every admitted state.
The coefficient z and all remaining successor content may vary with the state.

L_z is also the quarter phase of the previously calculated left family. The
whole phase family cannot return this kernel at every parameter, although its
identity member does. No claim identifies every Cayley or DRK construction
with this pure-left candidate or with this kernel representative. Prescribed
fiber transport for a different line-valued representation is not supplied
or replaced by scalar renormalization here.
-/

noncomputable section
namespace Drk.FPL.OctonionicLeftReturnConstruction
open OctonionicBoundaryObstruction OctonionicRelativePrimitive OctonionicCubicEndpoint
open Drk.DRK

private theorem generator_one (z : Vertical) : leftGenerator z OctonionicCubicEndpoint.one = (0, z) :=
  mul_one (0, z)

private theorem small_scaling (x y : Horizontal) :
    ∃ t : ℝ, t ≠ 0 ∧ normSq (t • x) < 1 ∧ normSq (t • y) < 1 := by
  let d := 1 + normSq x + normSq y
  have hx := normSq_nonneg x
  have hy := normSq_nonneg y
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d⁻¹, inv_ne_zero (ne_of_gt hd), ?_, ?_⟩
  all_goals
    rw [normSq_smul, inv_pow, inv_mul_lt_one₀ (sq_pos_of_pos hd)]
    dsimp [d]
    nlinarith [sq_nonneg (normSq x + normSq y)]

private theorem ordered_pair_smul (t : ℝ) (p q : Horizontal) :
    octMul (octConj (t • q)) (t • p) = t ^ 2 • octMul (octConj q) p := by
  apply Prod.ext
  · dsimp [octMul, octConj, gram]
    simp [Fin.sum_univ_succ]
    ring
  · funext i
    fin_cases i <;> dsimp [octMul, octConj, cross] <;> ring

/-- For a real linear action, interior exact return determines its full ordered product on every source pair. This readout retains every octonionic component. -/
-- Review role: MAIN | OctonionicLeftReturnConstruction.ordered_pair_of_local_kernel_return
theorem ordered_pair_of_local_kernel_return (Q : Horizontal →ₗ[ℝ] Horizontal)
    (hreturn : ∀ p q, normSq p < 1 → normSq q < 1 → kernel (Q p) (Q q) = kernel p q)
    (p q : Horizontal) : octMul (octConj (Q q)) (Q p) = octMul (octConj q) p := by
  obtain ⟨t, ht, hp, hq⟩ := small_scaling p q
  have h := ordered_pair_eq_of_kernel_eq (hreturn (t • p) (t • q) hp hq)
  rw [map_smul, map_smul, ordered_pair_smul, ordered_pair_smul] at h
  exact (smul_right_injective Horizontal (pow_ne_zero 2 ht)) h

/-- Even strictly interior source labels exclude exact literal kernel return by any pure-left generator. All later compatibility identities follow from this exact return. -/
-- Review role: MAIN | OctonionicLeftReturnConstruction.no_exact_left_generator_return_on_interior
theorem no_exact_left_generator_return_on_interior (z : Vertical) :
    ¬ (∀ p q, normSq p < 1 → normSq q < 1 →
      kernel (leftGenerator z p) (leftGenerator z q) = kernel p q) := by
  intro hreturn
  have hone : normSq OctonionicCubicEndpoint.one = 1 := by
    norm_num [normSq, OctonionicCubicEndpoint.one, gram]
  have hhalf : normSq ((1 / 2 : ℝ) • OctonionicCubicEndpoint.one) < 1 := by
    rw [normSq_smul, hone]
    norm_num
  have hz : gram z z = 1 := by
    have h := ordered_pair_eq_of_kernel_eq (hreturn
      ((1 / 2 : ℝ) • OctonionicCubicEndpoint.one)
      ((1 / 2 : ℝ) • OctonionicCubicEndpoint.one) hhalf hhalf)
    rw [conj_mul_self, conj_mul_self] at h
    have hr := congrArg Prod.fst h
    change normSq (leftGenerator z ((1 / 2 : ℝ) • OctonionicCubicEndpoint.one)) =
      normSq ((1 / 2 : ℝ) • OctonionicCubicEndpoint.one) at hr
    rw [map_smul, normSq_smul, normSq_smul, generator_one, hone] at hr
    simp only [normSq, zero_pow (by decide : 2 ≠ 0), zero_add] at hr
    linarith
  have hb (x y : Horizontal) :
      beta (leftGenerator z x) (leftGenerator z y) = beta x y :=
    congrArg Prod.snd (ordered_pair_of_local_kernel_return (leftGenerator z) hreturn y x)
  have hz0 : z = 0 := by
    apply OctonionicLeftBoundaryDefect.coefficient_zero_of_defect_zero z
    intro x y
    have h := hb x (leftGenerator z y)
    rw [leftGenerator_sq, hz, beta_smul_right] at h
    change beta (leftGenerator z x) y + beta x (leftGenerator z y) = 0
    simp only [neg_smul, one_smul] at h
    rw [← h]
    exact add_neg_cancel _
  simp [hz0, gram] at hz

/-- Global exact return is impossible for the same pure-left generator, with no supplied unit or nonzero condition. -/
-- Review role: MAIN | OctonionicLeftReturnConstruction.no_exact_left_generator_return
theorem no_exact_left_generator_return (z : Vertical) :
    ¬ (∀ p q, kernel (leftGenerator z p) (leftGenerator z q) = kernel p q) := by
  intro h
  exact no_exact_left_generator_return_on_interior z (fun p q _ _ => h p q)

/-- The quarter phase is definitionally the tested left generator after evaluating its trigonometric coefficients. -/
-- Review role: MAIN | OctonionicLeftReturnConstruction.no_exact_quarter_phase_return
theorem no_exact_quarter_phase_return (z : Vertical) :
    ¬ (∀ p q, kernel (phaseAction z (Real.pi / 2) p)
      (phaseAction z (Real.pi / 2) q) = kernel p q) := by
  simpa only [phaseAction_eq, Real.cos_pi_div_two, Real.sin_pi_div_two,
    zero_smul, one_smul, zero_add] using no_exact_left_generator_return z

/-- The same phase family cannot return the literal kernel at every parameter: its quarter phase already fails. -/
-- Review role: MAIN | OctonionicLeftReturnConstruction.no_exact_phase_family_return
theorem no_exact_phase_family_return (z : Vertical) :
    ¬ (∀ t : ℝ, ∀ p q, kernel (phaseAction z t p) (phaseAction z t q) = kernel p q) := by
  intro h
  exact no_exact_quarter_phase_return z (h (Real.pi / 2))

private theorem kernel_nonzero : kernel ≠ 0 := by
  intro h
  have he := congrArg Prod.fst (congrFun (congrFun h 0) 0)
  norm_num [kernel_zero_left, OctonionicCubicEndpoint.one] at he

/-- Evaluate the input state's internally carried kernel at both images under that same state's left generator. -/
-- Review role: BRIDGE | OctonionicLeftReturnConstruction.proposal
def proposal {State : Type*}
    (kernelIn : State → Horizontal → Horizontal → Horizontal)
    (extra : State → Prop) (z : State → Vertical) (next : State → State) :=
  CarriedKernelReturn.proposal kernel kernel_nonzero
    kernelIn extra (fun s => leftGenerator (z s)) next

/-- The actual first output of this carried-kernel action cannot satisfy an admitted transition. Kernel exactness is derived from the transition itself. -/
-- Review role: MAIN | OctonionicLeftReturnConstruction.no_transition
theorem no_transition {State : Type*}
    (kernelIn : State → Horizontal → Horizontal → Horizontal)
    (extra : State → Prop) (z : State → Vertical) (next : State → State)
    (D : (proposal kernelIn extra z next).AdmittedDomain)
    (s t : State) : ¬ D.Transition s t := by
  intro h
  apply no_exact_left_generator_return (z s)
  exact CarriedKernelReturn.exact_return_of_transition _ _ kernelIn extra _ next D h

/-- Prior production would be a forbidden transition of the same pure-left
carried-kernel action, so even one admitted state is impossible. -/
-- Review role: MAIN | OctonionicLeftReturnConstruction.admitted_empty
theorem admitted_empty {State : Type*}
    (kernelIn : State → Horizontal → Horizontal → Horizontal)
    (extra : State → Prop) (z : State → Vertical) (next : State → State)
    (D : (proposal kernelIn extra z next).AdmittedDomain)
    (s : State) : ¬ D.admitted s := by
  intro hs
  obtain ⟨p, hp, hout⟩ := D.prior hs
  exact no_transition kernelIn extra z next D p s ⟨hp, hout, hs⟩

/-- Arbitrary evolution of the remaining state content cannot supply a nonempty reproductive branch of this specified action. -/
-- Review role: MAIN | OctonionicLeftReturnConstruction.no_branch
theorem no_branch {State : Type*}
    (kernelIn : State → Horizontal → Horizontal → Horizontal)
    (extra : State → Prop) (z : State → Vertical) (next : State → State)
    (D : (proposal kernelIn extra z next).AdmittedDomain) : ¬ D.ReproductiveBranch := by
  intro B
  obtain ⟨s, hs⟩ := B.nonempty
  obtain ⟨t, ht⟩ := B.continues hs
  exact no_transition kernelIn extra z next D s t ht

end Drk.FPL.OctonionicLeftReturnConstruction
