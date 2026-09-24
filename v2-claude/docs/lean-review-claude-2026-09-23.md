# Review of the FPL Lean development (v2), September 23, 2026

Scope: every module under `Drk/Papers/` (26 files, ~5,000 lines, 288 theorems,
69 definitions, 8 structures), the 17 check files, the two frozen papers
(DRK September 11 revision; No Free Parameters v6), and the status documents.
`lake build` passes (2,920 jobs) and the axiom audit reports only
`propext`, `Classical.choice`, `Quot.sound`. Nothing below is a soundness
complaint. Every theorem is true. The problems are faithfulness, circularity,
duplication, and one type-level confusion.

## 1. Verdict in one paragraph

The development contains a correct and reusable **downstream half** of the
paper's argument: exact Gram return forces an isometry, a nontrivial two-term
return `aI + bQ` with skew `Q` forces `Q² = −ω²I`, that generates `ℝ[Q] ≅ ℂ`
and the Euler half-return, and "boundary response = one complex line" plus
"dim = n − 1" gives `n = 2`. It does **not** contain the **upstream half**: no
theorem derives the two-term return, the boundary absorber, single-channel
canonicity (C5, C6), field selection (`F = ℂ` from `{0,1,3,7}`), the CR count,
or exhaustion (C7) from the DRK datum. Every route that claims to "prove C7"
takes a hypothesis that the code itself proves equivalent to C7. The
assumption that "everything necessary is present" holds for the downstream
half only. The upstream half is missing not because of Lean plumbing but
because the papers give no mathematical definition of "intrinsically
generated" that has consequences, so there is nothing yet to formalize.

## 2. What is genuinely proved and should be kept

| Module | Result | Assessment |
| --- | --- | --- |
| `Closure`, `History` | Pair-valued exact output, proper carriage on both sides, predecessor/successor chains. | Sound structural interface. Strict growth `K ⊊ Σ ⊊ Σ′` (paper's C1) is not encoded; `properlyCarries` is an arbitrary relation, instantiated as `True` in every check of the C7 chain (`ConjunctiveReturnChecks`, `MetricReturnChecks`, `ReturnBalanceChecks`) and nontrivially only in `ClosureChecks`, `ProducedResponseChecks`, `WholeStateResponseChecks`. |
| `KernelTransport` | `ReturnsKernel T ↔ T*T = 1` via density of kernel sections. | The best lemma in the repo. Keep. |
| `ReturnInvariant` | For skew `Q`: `aI+bQ` returns `K` iff `a²I − b²Q² = I`; `b ≠ 0` gives `Q² = ((a²−1)/b²) I`; nonzero `Qv` gives `Q² = −ω²I`, `a²+ω²b² = 1`; `kernelDefect` characterizations. | Correct and the real mathematical core. Keep `gram_identity`, `skew_of_kernel_flow`, `twoTerm_returns_iff`, `quadratic_of_return`, `negative_quadratic_of_return`, `kernelDefect_*`, `returns_iff_defect_zero`. |
| `ConjunctiveReturn` §Algebra | `Q² = −ω²I, ω > 0 ⇒ ℝ[Q] ≅ ℂ`, `exp(tQ) = cos·1 + sin·Q/ω`, Euler half and full return. | Correct; this is the strongest of three versions of the same result (see §4). Keep this one. |
| `Exhaustion.ResponseData.dimension_two` | `E = L ∧ dim_ℂ L = 1 ∧ dim_ℂ E = n−1 ⇒ n = 2`. | Correct, trivially. It is the paper's Theorem "Dimension Two" with C7, the complex-line bridge and the CR count as explicit inputs. This is the honest form of the selection theorem. |
| `BoundaryTest` | Center of the Heisenberg algebra `E × ℝ` is the real axis, in any horizontal dimension; unitary equivariance. | Correct. Covers the complex row of the paper's classification table only. |
| `RecursiveResponse`, `ProducedResponse`, `ReturnBalance`, `WholeStateResponse` | Orbit/transport calculus: derivative of the iterated update, admitted variations transported, pair response is `(0, w)`, zero return derivative, chain-rule cancellation. | Correct generic calculus. Thin content; the interesting part is that the *conjunction* of these constraints has no selective force (see `ResponseGap`). |
| `MetricReturn.inner_zero_of_preserved_norm` | Norm-preserving flow has a skew generator (real form). | Keep as the real-inner-product counterpart of `skew_of_kernel_flow`. |
| `ResponseGap` | A two-complex-dimensional chart satisfies quadratic/Euler return, metric preservation, nonzero balanced contributions at every return, and still retains an extra direction. | Important **negative** result: the analytic conjunction does not imply whole-chart cyclicity. Keep as a regression test. |
| `FixedMeasure`, `KernelRepresentation`, `Analytic`, `PointMeasureObstruction`, `BallNormalization` | Small isolated facts. | Correct; peripheral. |

## 3. Broken or circular arguments

### 3.1 "C7 proved by contradiction" is C7 ⇒ C7

`JointResponse.kernel_defect_of_not_c7` and `kernel_defect_of_not_c7_twoTerm`
prove `¬C7 → ∃ z w, kernelDefect T z w ≠ 0` under
`hchannel : ∀ x ∈ admitted, T x ∈ absorber`. With `T` an isometry (or any
injective map with a polynomial inverse) and `absorber ≤ admitted`, `hchannel`
already forces `admitted = absorber`. The code proves this itself:
`Exhaustion.scalar_containment_iff_c7` (for scalar transports) and
`single_channel_evaluation_iff_c7` (for the two-term transport) show the
premise is equivalent to C7. The September 23 audit withdrew `SingleChannel`
for exactly this reason but left `hchannel` in place, and the September 22
state review still says "C7 has a checked proof by contradiction in Lean".
That sentence should be retracted. The dependency is:

```
hchannel (≡ C7 for these T)  +  T*T = I   ⟹   C7
```

The seven recursive wrappers in `ConjunctiveReturn` (`c7_at_every_recursive_return`,
`recursive_scalar_conclusions_with_c7`, `recursive_evaluated_response_with_c7`,
`recursive_evaluated_c7_and_renewed_response`, `recursive_primitive_absorber_identification`,
`recursive_c7_and_renewed_response`) and `C7Euler.recursive_boundary_dimension_two`
apply this at `orbit P n s` with `hchannel` quantified over all `n`. Recursion
adds nothing: the hypothesis is supplied at every step.

### 3.2 The evaluated-image "C7" is not the paper's C7

`ResponseData.evaluated A T` sets `absorber := T(A)`, so `C7` there means
`A = T(A)`. `evaluated_response_c7` proves that an isometry with polynomial
inverse preserving `A` maps `A` onto `A`. That is true of every unitary on
every invariant subspace. The paper's C7 is `E_∂ = L_R` with `L_R` a **line**.
`JointResponseChecks` proves this "C7" for an arbitrary `A : Submodule ℂ H`
with the phase map `i·id`, which demonstrates the point: the statement has no
dimensional content.

### 3.3 `C7Euler` changes the complex structure and then counts in it

`C7Euler.complexAction` installs a new `Module ℂ E` in which `i` acts as
`Q/ω`. `generatedResponse` sets `absorber := span_ℂ'{u} = ℝ[Q]·u`. C7 for this
data says `V = span_ℝ{u, Qu}`. The count hypothesis `hcount` is
`finrank_ℂ' V = n − 1` **in the induced structure**, and `finrank_ℂ'(ℝ[Q]u) = 1`
by construction. So `n = 2` follows from `hC7` and `hcount` with no geometric
input: `boundary_selection_of_return_c7` is `Exhaustion.dimension_two` with
`hcomplexLine := finrank_span_singleton`. Worse, the paper's count
`dim_ℂ E_∂ = n − 1` is taken in the ambient CR structure of `∂CHⁿ`, not the
`Q`-induced one. Unless `Q = ω·i` on `V` (the check file's only nontrivial
instance), the two counts are about different objects. The documentation
concedes "the count is in the induced complex structure" but presents the
module as "building on C7 with Euler to obtain complexity and n = 2". It
obtains neither: complexity of the scalar algebra was already
`generated_algebra_dimension`, and `n = 2` was already `dimension_two`.
`C7Euler` (304 lines, 20 declarations) should be deleted.

### 3.4 The two-term return is supplied, not derived

Everything from `Q² = −ω²I` onward is conditional on the actual return being
`aI + bQ` with `b ≠ 0`, `Q` skew, and `Qu ≠ 0`. `joint_recursive_consequences`
takes 30-odd hypotheses (`hgram`, `hflow`, `hderiv`, `hidentify`, `hphase`,
`hformula`, `hH`, `hV`, `hJoint`, `hmetric`, `hanalytic`, ...) that jointly
specify the answer; no hypothesis constrains another, and the conclusion is a
six-fold conjunction of independently provable facts. The only check
instantiation is `action s = some (1, s)` on `ℝ` with `admitted = True`,
`properlyCarries = True`, `Q = i`, `U t = e^{it}`: the identity map with
kernel `1`. A test on which nothing can fail cannot detect a vacuous theorem.

### 3.5 Field selection, the CR count, and C5/C6 have no Lean counterpart

The paper's only genuinely selective step is the floor/ceiling pincer
`1 ≤ dim_ℝ V_∂ ≤ 1` against the rank-one table `{0,1,3,7}`. Nothing in the
build states or uses that table, the quaternionic/octonionic isotropy action,
or "no invariant line". `BoundaryTest` handles the complex row only.
`dim_ℂ E_∂ = n − 1` is a hypothesis (`hcount`) in every theorem that uses it;
the only "count" in the code is `finrank ℂ (ℂ^m) = m`. C5 is represented by
`PhaseResponse.phaseLine` (`span_ℝ{i·k}`, a real line, trivially rank one) and
by `ScalarResponse.absorber` (Riesz line of a supplied functional). C6 is
represented by `SingleChannel`, `normal_fixed`, `phaseLine_equivariant`, and
`center_preserved_by_bracket_equiv`, four unrelated constructions never
identified with each other or with C7's `absorber`.

### 3.6 `Requirements` and `C7FromFullConjunction` are empty bookkeeping

`JointResponse.Requirements` is seven uninterpreted predicates.
`necessity_iff_each` is `forall_and`. `C7FromFullConjunction` is a `Prop` with
no inhabitant. These files record the shape of an obligation, not progress
toward it.

## 4. Duplication and variables that should be linked

1. **Three derivations of `ℝ[Q] ≅ ℂ` and Euler.** `QuadraticReturn.complex_classification`
   (inputs: `finrank = 2`, `adjoin = ⊤`, a period), `MetricReturn.complex_classification_of_metric`
   (inputs: `finrank = 2`, `adjoin = ⊤`, metric), `ConjunctiveReturn.scalarMap`/`generated_algebra_dimension`
   (input: `Q² = −ω²I`). The third has the weakest hypotheses and proves the
   others' `finrank = 2` as a conclusion. `QuadraticEuler.{half_return,
   normalized_half_return, full_return, return_flow_formula, normalized_square}`
   duplicate `ConjunctiveReturn.{euler_half_return, positive_full_return,
   exponential_formula, normalized_mul}`. `C7Euler.generatedComplexEquiv` is the
   inverse of an equivalence already built inside `generated_algebra_dimension`.
   `normalized` and `normalizedGenerator` are the same definition `w⁻¹ • Q`.
   Delete `QuadraticReturn`, `QuadraticEuler`, and all of `MetricReturn` except
   `inner_zero_of_preserved_norm`.
2. **Three complex-module constructions** on the response: the ambient
   `InnerProductSpace ℂ H`, `QuadraticEuler.complexModule e`, and
   `C7Euler.complexAction`. The last two shadow the first. Use the ambient one
   and state `Q = ω • i` on `V` as the hypothesis when it is needed.
3. **The frequency `ω`** is buried as `∃ w` inside `ScalarConclusions`, then
   re-extracted by `Classical.choose` as `C7Euler.returnFrequency`, so downstream
   statements mention an opaque term. It should be a field of a structure.
4. **`ScalarConclusions` bundles seven facts** of which four (`finrank = 2`,
   Euler half, full return) follow from the other three (skew, `Q² = −ω²`,
   `a²+ω²b² = 1`). Every consumer uses only the three. `MetricReturn.Conclusions`
   and the conclusion of `QuadraticEuler.joint_scalar_horizontal_restriction` are
   two more bundles of the same facts.
5. **Twelve "exhaustion" theorems** that are one lemma: `exhaustion_of_faithful_channel`,
   `exhaustion_of_metric_preserving_channel`, `exhaustion_of_finite_metric_channel`,
   `exhaustion_of_kernel_return`, `exhaustion_of_twoTerm_kernel_return`,
   `evaluated_response_c7`, `c7_of_return_identity`, `ScalarResponse.exhaustion_of_metric_preserving_correction`,
   `WholeStateResponse.exhaustion_of_actual_action`, `RecursiveResponse.exhaustion_of_recursive_constraints`,
   `exhaustion_of_recursive_balance`, `RecursiveJoint.cyclicity_of_recursive_constraints`,
   `MetricReturn.cyclicity_of_actual_action`. All say: an injective map from `A`
   into a subspace `L ≤ A` (finite-dimensional, or with a polynomial inverse)
   forces `A = L`. Keep `c7_of_return_identity` and `exhaustion_of_finite_metric_channel`;
   delete the rest.
6. **Eight recursive wrappers** (§3.1) that apply a pointwise lemma at
   `orbit P n s`. Replace by one lemma `∀ x, D.admitted x → Φ x` plus
   `orbit_admitted`.
7. **Unbundled return data.** `Q`, `u`, `a`, `b`, `U`, `A`/`V`, `R` are passed as
   separate `F → _` functions in every recursive theorem, and the triple
   `kernelValue`/`hmaintained`/`hgram` is repeated in four theorems.
   `WholeStateResponse.gramReturn T z w` is the right-hand side of `hgram` in
   `joint_recursive_consequences` written out longhand, and
   `gram_return_of_transition` already derives `ReturnsKernel` from a Gram
   action but `ConjunctiveReturn` re-proves it inline as `hreturn`.
8. **Local instances copied.** `NormedSpace ℝ H := restrictScalars` and
   `IsScalarTower ℝ ℂ H` appear in `PhaseResponse`, `WholeStateResponse`,
   `ConjunctiveReturn`, and `C7EulerChecks`; `ContinuousSMul ℝ ℂ` appears in
   `QuadraticReturn`, `QuadraticEuler`, `ConjunctiveReturn`. Put them in one
   `Drk/Common.lean`.
9. **Three "real lines" never identified:** `PhaseResponse.phaseLine`,
   `ScalarResponse.absorber`, the vertical axis of `BoundaryTest`. The paper has
   one `L_R`.
10. **Small trivia to drop:** `eigenmode_invariant`, `det_returnMatrix`,
    `returnMatrix`, `ellipse_multiplicative`, `frequency_square_eq`,
    `phase_return_iff`, `higher_complex_dimension_kernel_defect`,
    `horizontal_phase_response_positive`, `phase_balance_requires_horizontal`,
    `absorber_mismatch_has_independent_evaluations`, `identify_evaluated_absorber`,
    `independent_pair_of_absorber_mismatch`, `absorber_eq_of_single_channel`,
    `singleChannel_iff_eq`, `SectionRecursion` (whole module: consequences of an
    idempotent action that no realization uses).

Rough count after the cuts: about 60 theorems instead of 288, in 12 files
instead of 26, with no loss of proved content relevant to the paper.

## 5. What is missing, and whether it is present in another form

| Paper step | Lean status | Present elsewhere? |
| --- | --- | --- |
| C1 strict growth `K ⊊ Σ ⊊ Σ′` | Not encoded (V2-001). | No. DRK's revision dropped it; FPL v6 still uses it. Decide which. |
| C3 intrinsic generation | Not encoded; `ClosureProposal.action` is arbitrary. | **No, and not in the papers either.** The paper's Theorem "Intrinsic Generation" is a stipulation, not an argument. This is the actual gap. |
| C4 integral well-posedness | `Analytic`, `KernelRepresentation`: conditional. | Partially; the whole-state integral is not constructed. |
| C5 nonempty absorber line | `phaseLine`, `ScalarResponse.absorber`: lines exist, but from supplied data. | Only trivially. |
| C6 canonical, single channel | Four unrelated invariance lemmas. | No. |
| Field selection `F = ℂ` | Absent. | No. Needs the rank-one table and a definition of "canonical line". The pincer itself is `dim_ℝ Im F = 1 ↔ F = ℂ`. |
| `J² = −I`, Euler | `ReturnInvariant` + `ConjunctiveReturn` §Algebra. | **Yes**, conditional on the two-term return. |
| CR count `n − 1` | Hypothesis everywhere. | No. |
| C7 `E_∂ = L_R` | Hypothesis everywhere (sometimes disguised, §3.1–3.3). | No. |
| `n = 2` | `Exhaustion.dimension_two`. | **Yes**, given C7 and the count. |
| CH² realizes the datum | Absent (FPL-007). | No. |

So the claim "everything necessary is present" is true for the row-set
{Euler, `n = 2`} and false for every other row. Rewiring the existing lemmas
cannot produce C3, C5, C6, field selection, the count, or C7, because none of
them is implied by the algebra of an isometry `aI + bQ` (as `ResponseGap` and
`scalar_containment_iff_c7` already demonstrate from inside the build).

## 6. Recommendation

### 6.1 Restructure (mechanical, low risk, do first)

1. Work in `v2-claude`; leave `v2` frozen.
2. Delete `C7Euler`, `QuadraticReturn`, `QuadraticEuler`, `RecursiveJoint`,
   `SectionRecursion`, most of `MetricReturn`, the seven recursive wrappers and
   the `SingleChannel` family, `Requirements`, `C7FromFullConjunction`, and the
   trivia in §4.10. Keep `ResponseGap` as a test.
3. Introduce one structure and derive everything from it:

   ```lean
   structure ReturnRealization (X H) [...] [RKHS ℂ H X ℂ] where
     Q : H →L[ℂ] H
     skew : Q.adjoint = -Q
     a b : ℝ
     hb : b ≠ 0
     returns : KernelTransport.ReturnsKernel (twoTerm Q a b)
     u : H
     response_ne : Q u ≠ 0
   -- derived, as definitions/theorems, not existentials:
   def ReturnRealization.ω ... ; theorem ω_pos ; theorem quad : Q*Q = -(ω²)•1
   theorem ellipse : a² + ω²b² = 1 ; theorem algebra_dim ; theorem euler ...
   ```

   This replaces `ScalarConclusions`, `Conclusions`, `returnFrequency`, and the
   `F → _` argument lists.
4. One conditional selection theorem, with the paper's inputs named honestly:

   ```lean
   theorem fpl_conditional (R : ReturnRealization X H) (V : Submodule ℂ H)
       (hC7 : V = Submodule.span ℂ {R.u})     -- paper C7, ambient complex structure
       (hcount : Module.finrank ℂ V = n - 1)   -- paper CR count
       : n = 2
   ```
5. One file `OpenObligations.lean` containing `def`s (no proofs, no `sorry`, no
   axioms) for `IntrinsicGeneration`, `FieldSelection`, `CRCount`,
   `BoundaryExhaustion`, `CH2Realizes`, and a top-level
   `theorem FixedPointLaw : IntrinsicGeneration → ... → SelectsCH2` whose
   hypothesis list *is* the gap. The current layout scatters the same gap across
   26 files and 20 status documents, which is why the state reviews keep
   re-describing it.
6. Move the shared local instances to `Drk/Common.lean`.
7. Fix the `ClosureProposal` interface to carry the paper's C1 (`K ⊊ Σ ⊊ Σ′`)
   or record explicitly that v2 follows the DRK revision instead.

### 6.2 Add the one part of DRK that is real analysis (medium effort, high value)

DRK §§6–7 (DRK-009 to DRK-013: nonzero sections iff positive diagonal,
overlap bound `|Φ̂| ≤ 1` by Cauchy–Schwarz, phase–contrast relation, the
half-Hessian identity `g_Φ̂ = ½ g_K`, semipositivity) are ordinary theorems
about positive Hermitian kernels on complex manifolds. They are the only part
of the DRK paper with analytic content and none of it is in Lean. Mathlib has
what is needed (`RKHS`, `Complex` calculus, positive semidefinite kernels).
This would be the first Lean result in the project that a referee would
recognize as a theorem about the paper's objects.

### 6.3 The actual blocker (research, not Lean)

The upstream half needs a mathematical definition of "`K` generates `T_K`"
that has consequences. Concretely, for the argument to be checkable one must
write down, for a candidate `X` with kernel `K_X` and admitted state `Σ_X`, what
`T_{K_X}(Σ_X)` *is* as a formula, so that its first component can be computed
and compared with `K_X`. Two observations from the existing work constrain
what that formula can be:

- With the standard Bergman pairing and the candidate's own invariant measure,
  the Bergman projection is idempotent in **every** dimension, so the return
  scalar is `c = 1` for all `CHⁿ` (this is what `joint-test.md`'s Trial B found).
  The claimed `c₃ ≠ 1` for `CH³` therefore cannot come from that pairing. The
  author needs to specify which pairing, measure, or state gives a
  dimension-dependent scalar. Until that is specified there is no computation
  to formalize.
- Field selection is not a computation but a definition: "canonical line"
  must be defined so that `Sp(1)` on `Im ℍ` and `Spin(7)` on `Im 𝕆` fail it
  and `U(n−1)` on `ℝ` passes. Once defined (e.g. "a line fixed by the boundary
  isotropy group"), the irreducibility facts are provable in mathlib and the
  pincer `1 ≤ dim ≤ 1` becomes a real theorem with the classification table as
  its hypothesis.

Until those two definitions exist, further Lean work on C5–C7 will keep
producing theorems whose hypotheses are the conclusion in another spelling.
The restructuring in §6.1 makes that visible in one place, which is the most
useful thing the formalization can do for the paper right now.

## 7. Verification performed

- `lake build` in `v2`: success, 2,920 jobs.
- `scripts/check_lean_axioms.py`: passed, 17 check files, 291 theorem reports; `ClosureChecks` uses no axioms, all others only `propext`, `Classical.choice`, `Quot.sound`. No `sorryAx`.
- All 26 implementation modules and the `ConjunctiveReturnChecks`,
  `C7EulerChecks`, `JointResponseChecks` files read in full; the remaining
  check files were inspected for their instantiations only.
- No file in `v2` was modified. `v2-claude` is a byte copy plus this document.


## 8. Implementation status

§6.1 was implemented the same day in this folder (`v2-claude`); see
[the restructure note](lean-restructure-2026-09-23.md). §6.2 (DRK §§6–7)
and §6.3 (the two definitions) remain open.
